"""Thread-safe credential selection. Persist labels and decisions, never keys."""
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import threading
import time
import urllib.request
import urllib.error


class CredentialsExhausted(ValueError):
    pass


def quota_exhausted(errors):
    """A bare 429, overload, authentication failure or rate limit is not depletion."""
    text = json.dumps(errors, ensure_ascii=False).lower()
    return bool(re.search(
        r'insufficient[_ ](?:quota|balance|credits)|'
        r'(?:quota|credits?|balance|budget|tokens?)[_ ](?:exhausted|depleted)|'
        r'(?:exhausted|depleted)[_ ](?:quota|credits?|balance|budget|tokens?)|'
        r'(?:daily|weekly|monthly|total|spending|usage)[_ ](?:usage[_ ])?limit'
        r'.{0,80}(?:reached|exceeded|exhausted)|'
        r'(?:reached|exceeded|exhausted).{0,80}(?:daily|weekly|monthly|spending|usage)[_ ](?:usage[_ ])?limit|'
        r'(?:额度|余额|积分|配额).{0,15}(?:不足|耗尽|用完)|'
        r'(?:日|周|月)(?:用量|使用量|额度).{0,15}(?:上限|超限)|'
        r'(?:usage_limit_reached|credit_balance_too_low|quota_exceeded|exceeded_current_quota_error)', text))


class CredentialPool:
    def __init__(self, policy, state_file=None):
        self.env_key = policy['env_key']
        self._keys = []
        for index, name in enumerate(policy['key_files'], 1):
            value = Path(name).expanduser().read_text().strip()
            if not value or len(value.splitlines()) != 1 or value != value.strip('"\''):
                raise ValueError('credential key-%d must contain one unquoted key' % index)
            self._keys.append(value)
        if len(set(self._keys)) != len(self._keys):
            raise ValueError('credential pool contains duplicate keys')
        self._lock = threading.Lock()
        self._retired = set()
        self._next = 0
        self._history = []
        self._checks = [threading.Lock() for _ in self._keys]
        self._last_checks = {}
        self.state_file = None if state_file is None else Path(state_file)
        with self._lock:
            self._save()

    def _save(self):
        if self.state_file is None:
            return
        state = {'updated_at': datetime.now(timezone.utc).isoformat(),
                 'total_keys': len(self._keys),
                 'available_keys': ['key-%d' % (i + 1) for i in range(len(self._keys))
                                    if i not in self._retired],
                 'exhausted_keys': ['key-%d' % (i + 1) for i in sorted(self._retired)],
                 'events': self._history}
        temporary = self.state_file.with_suffix('.tmp')
        temporary.write_text(json.dumps(state, indent=2) + '\n')
        temporary.replace(self.state_file)

    def acquire(self, preferred=None):
        with self._lock:
            if preferred is not None and preferred not in self._retired:
                return preferred, {self.env_key: self._keys[preferred]}
            for offset in range(len(self._keys)):
                index = (self._next + offset) % len(self._keys)
                if index not in self._retired:
                    self._next = (index + 1) % len(self._keys)
                    return index, {self.env_key: self._keys[index]}
            raise CredentialsExhausted('all credential keys have exhausted their quota')

    def retire(self, index, job):
        with self._lock:
            if index not in self._retired:
                self._retired.add(index)
                self._history.append({'at': datetime.now(timezone.utc).isoformat(),
                                      'key': 'key-%d' % (index + 1), 'job': job,
                                      'reason': 'quota_exhausted'})
                self._save()
                print('Credential key-%d quota exhausted; %d key(s) remain.' % (
                    index + 1, len(self._keys) - len(self._retired)), flush=True)

    def exhausted(self):
        with self._lock:
            return len(self._retired) == len(self._keys)

    def quota_failure(self, index, errors, config, model, evidence, timeout=10):
        """Resolve opaque CLI 429s via a bounded host-only diagnostic request."""
        if quota_exhausted(errors):
            return True
        if '429' not in json.dumps(errors) or timeout <= 0:
            return False
        started = time.monotonic()
        if not self._checks[index].acquire(timeout=max(.01, timeout)):
            return False
        try:
            with self._lock:
                if index in self._retired:
                    return True
                cached = self._last_checks.get(index)
            if cached and time.monotonic() - cached[0] < 30:
                return cached[1]
            remaining = timeout - (time.monotonic() - started)
            if remaining <= 0:
                return False
            prefix = 'model_providers.%s.' % config['codex_config']['model_provider']
            base = config['codex_config'].get(prefix + 'base_url', '')
            if not base.startswith('https://'):
                return False
            payload = {'model': model['id'], 'reasoning': {'effort': model['reasoning_effort']},
                       'input': 'Reply OK. Do not call tools.', 'max_output_tokens': 64,
                       'stream': False}
            request = urllib.request.Request(base.rstrip('/') + '/responses',
                data=json.dumps(payload).encode(), headers={
                    'Authorization': 'Bearer ' + self._keys[index],
                    'Content-Type': 'application/json', 'User-Agent': 'codex_cli_rs/0.167.0'},
                method='POST')
            # Do not forward credentials to a redirected host.
            class NoRedirect(urllib.request.HTTPRedirectHandler):
                def redirect_request(self, *args, **kwargs):
                    return None
            record = {'key': 'key-%d' % (index + 1), 'http_status': None}
            body = ''
            try:
                with urllib.request.build_opener(NoRedirect()).open(request, timeout=remaining) as response:
                    record['http_status'] = response.status
                    body = response.read(16384).decode(errors='replace')
            except urllib.error.HTTPError as error:
                record['http_status'] = error.code
                body = error.read(16384).decode(errors='replace')
            except (OSError, ValueError):
                record['diagnostic'] = 'transport_error_or_timeout'
            try:
                data = json.loads(body)
            except ValueError:
                data = {}
            error = data.get('error', {}) if isinstance(data, dict) else {}
            record['error'] = error
            if isinstance(data, dict) and isinstance(data.get('usage'), dict):
                record['diagnostic_usage'] = data['usage']
            depleted = record['http_status'] in (402, 403, 429) and quota_exhausted(error)
            record['quota_exhausted'] = depleted
            # Providers should never echo secrets, but do not trust their error bodies.
            serialized = json.dumps(record, ensure_ascii=False, indent=2)
            for key in self._keys:
                serialized = serialized.replace(key, '[REDACTED]')
            serialized = re.sub(r'sk-[A-Za-z0-9_-]+', '[REDACTED]', serialized)
            Path(evidence).write_text(serialized + '\n')
            with self._lock:
                self._last_checks[index] = (time.monotonic(), depleted)
            return depleted
        finally:
            self._checks[index].release()

    @property
    def size(self):
        return len(self._keys)
