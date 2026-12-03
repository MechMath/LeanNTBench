"""Replay one archived proof against a pinned local release image (offline)."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_evidence import historical_file
from evidence.holes import instrument

BASE = Path(__file__).resolve().parent
ROOT = BASE.parent

def select(path, model, problem):
    for line in path.read_text().splitlines():
        r = json.loads(line)
        if (r['model'], r['problem']) == (model, problem):
            return r
    raise ValueError(f'missing {model} {problem}')

def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('model')
    args.add_argument('problem')
    args.add_argument('--image', required=True)
    args.add_argument('--paper-1202', action='store_true', help='use the reconciled outcomes and frozen 707-target image')
    a = args.parse_args()
    input_file = historical_file
    checkpoints = BASE / 'evidence/accepted_checkpoints.jsonl'
    proof_file = BASE / 'evidence/accepted_proofs.jsonl'
    if a.paper_1202:
        supplement = BASE / 'paper-1202'
        with (supplement / 'canonical_solver_outcomes.csv').open() as stream:
            row = next((r for r in csv.DictReader(stream)
                        if (r['model'], r['problem']) == (a.model, a.problem)), None)
        if row is None or row['outcome'] != 'passed':
            raise ValueError(f'No accepted paper checkpoint for {a.model} {a.problem}')
        if row['input_source'] == 'revised_input':
            checkpoints = supplement / 'revised_checkpoints.jsonl'
            proof_file = supplement / 'revised_proofs.jsonl'
        def input_file(path):
            return (ROOT / path).read_bytes()

    if not re.fullmatch(r'(?:[^\s]+@)?sha256:[a-f0-9]{64}',a.image):
        raise ValueError('supply an immutable local image ID or registry digest')
    label = subprocess.check_output(['docker','image','inspect',a.image,'--format',
            '{{index .Config.Labels "org.leanntbench.release-sha256"}}'],text=True).strip()
    assert label == hashlib.sha256(input_file('snapshots/release.json')).hexdigest()
    cp = select(checkpoints,a.model,a.problem)
    proofs = select(proof_file,a.model,a.problem)['proofs']
    assert {k:hashlib.sha256(v.encode()).hexdigest() for k,v in proofs.items()} == cp['proof_hashes']
    with (BASE/'problem_domains.csv').open() as f:
        row = next(r for r in csv.DictReader(f) if r['id']==a.problem)
    source = input_file(row['path']).decode()
    template, count = instrument(source)
    assert set(proofs) == {f'{i}.lean' for i in range(1,count+1)}
    parent = ROOT/'.workspace'/'replay'
    parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        directory = Path(tmp)
        for name in ('harness','expected','candidate'):
            (directory/name).mkdir()
        harness, expected, candidate = [directory/name for name in ('harness','expected','candidate')]
        (harness/'expected').mkdir()
        (candidate/'Proofs').mkdir()
        for k,v in proofs.items(): (candidate/'Proofs'/k).write_text(v)
        (candidate/'Main.lean').write_text(template)
        (expected/'Main.lean').write_text('import Harness\n'+source)
        def run(cmd, mounts):
            base = ['docker','run','--rm','--pull=never','--network=none','--read-only','--cap-drop=ALL',
                    '--security-opt=no-new-privileges','--pids-limit=128','--memory=16g','--cpus=2',
                    '--user',f'{os.getuid()}:{os.getgid()}','--tmpfs','/tmp','--workdir','/benchmark']
            for src,dst,mode in mounts: base.extend(['-v',f'{src}:{dst}:{mode}'])
            result = subprocess.run([*base, '--entrypoint=lake', a.image, 'env', 'sh', '-ec', cmd],
                                    timeout=300, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if result.returncode:
                raise RuntimeError(f'Docker exited with {result.returncode}: {result.stdout}')
            return result.stdout
        run('lean --root=/src -o /harness/Harness.olean /src/Harness.lean',
            [(BASE/'evidence','/src','ro'),(harness,'/harness','rw')])
        compile_cmd='export LEAN_PATH="/harness:$(realpath -m .lake/build/lib/lean):$LEAN_PATH"; cd /work; lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o Main.olean Main.lean'
        for work in (expected,candidate):
            run(compile_cmd,[(harness,'/harness','ro'),(work,'/work','rw')])
        log=run('export LEAN_PATH="/harness:$LEAN_PATH"; lean --root=/src --run /src/Audit.lean',
                [(BASE/'evidence','/src','ro'),(harness,'/harness','ro'),(expected,'/harness/expected','ro'),(candidate,'/work','ro')])
        audit,=[json.loads(l.split(' ',1)[1]) for l in log.splitlines() if l.startswith('NTBENCH_AUDIT ')]
        assert audit['passed'] and audit['kernel_replay']
        for key in ('axioms','checked_declarations'):
            assert set(audit[key])==set(cp['audit'][key])
        print(json.dumps(dict(model=a.model,problem=a.problem,audit=audit),sort_keys=True))

if __name__=='__main__':
    main()
