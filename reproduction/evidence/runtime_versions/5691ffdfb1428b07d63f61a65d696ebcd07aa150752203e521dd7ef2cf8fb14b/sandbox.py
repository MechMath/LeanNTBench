"""A small, fail-closed Linux/bubblewrap runtime. Never mounts the repository."""
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import threading
import time

ACTIVE = set()
LOCK = threading.Lock()
STOP = threading.Event()


def terminate(process):
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def cancel_all():
    STOP.set()
    with LOCK:
        for process in list(ACTIVE):
            terminate(process)


def execute(command, cwd, log, seconds, stdin=None):
    """Logs live to files, so a silent or chatty process cannot defeat the timer."""
    if STOP.is_set():
        raise InterruptedError('evaluation interrupted')
    log = Path(log)
    started = time.monotonic()
    with log.open('wb') as out:
        process = subprocess.Popen(command, cwd=str(cwd), stdin=subprocess.PIPE,
                                   stdout=out, stderr=subprocess.STDOUT,
                                   start_new_session=True,
                                   env={'PATH': '/usr/bin:/bin', 'LANG': 'C.UTF-8'})
        with LOCK:
            ACTIVE.add(process)
        timed_out = False
        try:
            process.communicate(None if stdin is None else stdin.encode(), timeout=max(.01, seconds))
        except subprocess.TimeoutExpired:
            timed_out = True
            terminate(process)
            process.communicate()
        finally:
            # Also kill any descendants that retained this process group.
            terminate(process)
            process.wait()
            with LOCK:
                ACTIVE.discard(process)
    return {'returncode': process.returncode, 'timed_out': timed_out,
            'seconds': time.monotonic() - started}


def require_program(name):
    path = shutil.which(name)
    if not path:
        raise ValueError('required executable not found: ' + name)
    return Path(path).resolve()


def native_codex(binary='codex'):
    path = require_program(binary)
    with path.open('rb') as source:
        if source.read(4) == b'\x7fELF':
            return path
    # Official npm installs use a JS launcher around the platform ELF binary.
    package = path.parent.parent
    candidates = list(package.glob('vendor/*/bin/codex'))
    candidates += list(package.glob('node_modules/@openai/codex-*/vendor/*/bin/codex'))
    if len(candidates) != 1:
        raise ValueError('cannot locate native Codex binary; set codex_binary to its ELF path')
    return candidates[0].resolve()


class Runtime:
    def __init__(self, root, codex_binary='codex', cpus=None, memory_gb=16):
        self.root = Path(root)
        self.bwrap = require_program('bwrap')
        self.codex = native_codex(codex_binary)
        sysroot = subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'],
                                         cwd=str(root), text=True).strip()
        self.lean = Path(sysroot).resolve()
        self.packages = (self.root / '.lake/packages').resolve()
        self.cpus = cpus or sorted(os.sched_getaffinity(0))[:2]
        self.memory = int(memory_gb * 1024 ** 3)
        if not (self.packages / 'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file():
            raise ValueError('Mathlib cache missing; run lake exe cache get first')
        manifest = json.loads((self.root / 'lake-manifest.json').read_text())
        for package in manifest['packages']:
            directory = self.packages / package['name']
            if package['type'] != 'git':
                raise ValueError('only pinned Git dependencies are supported')
            revision = subprocess.check_output(['git', '-C', str(directory), 'rev-parse', 'HEAD'],
                                               text=True).strip()
            if revision != package['rev']:
                raise ValueError('dependency revision mismatch: ' + package['name'])
            dirty = subprocess.check_output(['git', '-C', str(directory), 'status', '--porcelain',
                                              '--untracked-files=no'], text=True)
            if dirty:
                raise ValueError('modified dependency sources: ' + package['name'])

    def command(self, work, harness, home, command, common=None, network=False,
                credentials=None, cpus=None):
        (Path(home) / '.codex').mkdir(parents=True, exist_ok=True)
        args = [str(self.bwrap), '--die-with-parent', '--new-session', '--unshare-all',
                '--cap-drop', 'ALL']
        if network:
            args += ['--share-net']  # Codex API only; its tool sandbox denies network.
        for directory in ('/usr', '/bin', '/lib', '/lib64', '/etc'):
            if Path(directory).exists():
                args += ['--ro-bind', directory, directory]
        args += ['--proc', '/proc', '--dev', '/dev', '--tmpfs', '/tmp',
                 '--dir', '/home', '--dir', '/home/solver',
                 '--bind', str(Path(home).resolve()), '/home/solver',
                 '--bind', str(Path(work).resolve()), '/work',
                 '--ro-bind', str(Path(harness).resolve()), '/harness',
                 '--ro-bind', str(self.lean), '/opt/lean',
                 '--ro-bind', str(self.codex.parent), '/opt/codex',
                 '--ro-bind', str(self.packages), '/deps']
        # Official npm distributions keep their sandbox binary beside bin/.
        # Preserve that relative layout inside the exported runtime.
        resources = self.codex.parent.parent / 'codex-resources'
        if resources.is_dir():
            args += ['--ro-bind', str(resources), '/opt/codex-resources']
        if common is not None:
            for src, dest in [('Common', '/work/Common'), ('Common.lean', '/work/Common.lean'),
                              ('.lake/build', '/work/.lake/build'),
                              ('lakefile.toml', '/work/lakefile.toml'),
                              ('lake-manifest.json', '/work/lake-manifest.json'),
                              ('lean-toolchain', '/work/lean-toolchain')]:
                args += ['--ro-bind', str((Path(common) / src).resolve()), dest]
        settings = {'HOME': '/home/solver', 'CODEX_HOME': '/home/solver/.codex',
                    'PATH': '/opt/lean/bin:/opt/codex:/usr/local/bin:/usr/bin:/bin',
                    'LEAN_PATH': '/work', 'LEAN_NUM_THREADS': str(len(cpus or self.cpus)),
                    'LANG': 'C.UTF-8', 'TERM': 'dumb'}
        settings.update(credentials or {})
        for name, value in settings.items():
            args += ['--setenv', name, value]
        return args + ['--chdir', '/work', '--', '/usr/bin/python3', '/harness/limits.py',
                       str(self.memory), ','.join(map(str, cpus or self.cpus))] + command

    def probe(self, directory, harness):
        directory = Path(directory)
        directory.mkdir(parents=True, exist_ok=True)
        work, home = directory / 'work', directory / 'home'
        work.mkdir()
        home.mkdir()
        code = ('import os; assert not os.path.exists(' + repr(str(self.root)) + '); '
                'print("isolated runtime ready")')
        result = execute(self.command(work, harness, home, ['python3', '-c', code]),
                         work, directory / 'probe.log', 15)
        if result['returncode']:
            raise ValueError('bubblewrap isolation failed; see ' + str(directory / 'probe.log'))
        # Fail before starting an API session if Codex cannot launch its tool
        # sandbox, or if that sandbox permits an Internet socket.
        script = work / 'network-probe.py'
        script.write_text('''import socket
try:
    connection = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
except PermissionError:
    print("tool network blocked")
else:
    connection.close()
    raise SystemExit("tool sandbox unexpectedly permits Internet sockets")
''')
        command = ['/opt/codex/codex', 'sandbox', '-c', 'sandbox_mode="workspace-write"',
                   '-c', 'sandbox_workspace_write.network_access=false', '--',
                   '/usr/bin/python3', '/work/network-probe.py']
        result = execute(self.command(work, harness, home, command, network=True),
                         work, directory / 'tool-sandbox.log', 30)
        if result['returncode'] or result['timed_out']:
            raise ValueError('Codex tool sandbox failed; see ' + str(directory / 'tool-sandbox.log'))
