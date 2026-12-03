"""Compile each installed reference file and inspect axioms of its compiled declarations."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import grade
import gen_index
import leanparse

ROOT = Path(__file__).resolve().parent.parent
AUDIT = r"""
import Lean
import Lean.Util.CollectAxioms
import MODULE
open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MODULE | throwError "missing compiled reference"
  let (original, region) ← readModuleData EXPECTED
  let requested : List String := TARGET_NAMES
  let mut equivalent : Array String := #[]
  let mut renamed : Array (String × String) := #[]
  let filePrefix := Name.mkSimple "MODULE"
  let localNames := original.constants.foldl (fun (ns : Std.HashSet Name) c => ns.insert c.name) {}
  let mut differences : Array (String × String) := #[]
  for ci in original.constants do
    if requested.contains ci.name.toString then
      let strip := env.getModuleIdxFor? ci.name != some idx && filePrefix.isPrefixOf ci.name
      let name := if strip then ci.name.replacePrefix filePrefix .anonymous else ci.name
      let reason := match env.find? name with
        | none => "missing_declaration"
        | some actual => Id.run do
          if env.getModuleIdxFor? name != some idx then return "not_local"
          if actual.isUnsafe || actual.isPartial then return "unsafe_or_partial"
          if ci.levelParams.length != actual.levelParams.length then return "universe_parameters"
          let ty := ci.type.instantiateLevelParams ci.levelParams (actual.levelParams.map Level.param)
          let ty := if strip then ty.replace fun e => match e with
            | .const n ls => if localNames.contains n && filePrefix.isPrefixOf n then
                some (.const (n.replacePrefix filePrefix .anonymous) ls) else none
            | _ => none
            else ty
          if let .ok true := Kernel.isDefEq env {} ty actual.type then return ""
          return "type_comparison_failed"
      if reason.isEmpty then
        equivalent := equivalent.push ci.name.toString
        if strip then renamed := renamed.push (ci.name.toString, name.toString)
      else differences := differences.push (ci.name.toString, reason)
  let mut state : CollectAxioms.State := {}
  for (name, ci) in env.constants.toList do
    if env.getModuleIdxFor? name == some idx && !ci.isUnsafe && !ci.isPartial then
      state := ((CollectAxioms.collect name).run env).run state |>.2
      for ax in state.axioms do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "disallowed axiom {ax} in {name}"
  let used := state.axioms.map Name.toString
  IO.println ("REFERENCE_AUDIT " ++ (Json.mkObj [("equivalent", toJson equivalent), ("renamed", toJson renamed), ("differences", toJson differences),
    ("axioms", toJson used)]).compress)
  Runtime.forget region
"""

# Applied after the exact statement has been marked with the release grader's
# target attribute. Lean supplies qualified names even for anonymous instances.
TARGETS = r"""
run_cmd do
  let env ← Lean.getEnv
  let names := env.constants.toList.filterMap fun (name, _) =>
    if leanNTBenchTarget.hasTag env name then
      some (name.toString, Lean.Meta.isInstanceCore env name)
    else none
  IO.println ("EXPECTED_TARGETS " ++ (Lean.toJson names).compress)
"""

def verify(row, work, env, stack_kb):
    path = ROOT / 'solutions' / Path(row['path']).name
    statement = (ROOT / row['path']).read_bytes()
    result = {'id': row['id'], 'file': str(path.relative_to(ROOT)), 'targets': row['targets'],
              'statement_sha256': hashlib.sha256(statement).hexdigest()}
    if not path.is_file():
        return dict(result, status='no_reference')
    data = path.read_bytes()
    result['sha256'] = hashlib.sha256(data).hexdigest()
    if leanparse.SORRY_RE.search(leanparse.strip_comments_and_strings(data.decode())):
        return dict(result, status='source_hole')
    module = path.stem
    log = work / (row['id'] + '.log')
    with tempfile.TemporaryDirectory(dir=work) as temp, log.open('w') as stream:
        directory = Path(temp)
        target = directory / (module + '.olean')
        inspector = directory / 'Inspect.lean'
        statement_dir = directory / 'original'
        statement_dir.mkdir()
        original = statement_dir / path.name
        source, count = grade.instrument(statement.decode())
        if count != len(row['targets']):
            return dict(result, status='inventory_mismatch', hole_declarations=count)
        original.write_text(source + '\n' + TARGETS)
        baseline = statement_dir / (module + '.olean')
        observed = {}
        commands = [
            ('statement', ['lean', '--root=' + str(statement_dir), '-o', str(baseline), str(original)]),
            ('compile', ['lean', '--root=solutions', '-o', str(target), str(path)]),
            ('audit', ['lean', str(inspector)]),
        ]
        for phase, cmd in commands:
            if phase == 'audit':
                names = '[' + ', '.join(json.dumps(n, ensure_ascii=False) for n in observed) + ']'
                inspector.write_text(AUDIT.replace('MODULE', module)
                                     .replace('EXPECTED', json.dumps(str(baseline)))
                                     .replace('TARGET_NAMES', names))
            if stack_kb is not None:
                cmd = [cmd[0], '-s', str(stack_kb), *cmd[1:]]
                result['thread_stack_kb'] = stack_kb
            run = subprocess.run(cmd, cwd=ROOT, env=dict(env, LEAN_PATH=str(directory)+os.pathsep+env['LEAN_PATH']),
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            stream.write(run.stdout)
            if run.returncode:
                failure = next((i for i, line in enumerate(run.stdout.splitlines())
                                if 'error:' in line or 'error(' in line), None)
                snippet = run.stdout[-1200:] if failure is None else '\n'.join(run.stdout.splitlines()[failure:])[:1200]
                return dict(result, status=phase+'_failed', returncode=run.returncode, detail=snippet)
            if phase == 'statement':
                tagged, = [json.loads(x[len('EXPECTED_TARGETS '):]) for x in run.stdout.splitlines()
                           if x.startswith('EXPECTED_TARGETS ')]
                observed = dict(tagged)
        rec, = [json.loads(x[16:]) for x in run.stdout.splitlines() if x.startswith('REFERENCE_AUDIT ')]
        checked = {}
        for label in row['targets']:
            if label.startswith('instance#'):
                matches = sorted(n for n, instance in observed.items() if instance)
                i = int(label.split('#')[1]) - 1
                matches = matches[i:i+1]
            else:
                matches = [n for n in observed if n == label or n.endswith('.' + label)]
            checked[label] = [n for n in matches if n in rec['equivalent']]
        ok = (len(observed) == len(checked) and set(rec['equivalent']) == set(observed)
              and all(len(names) == 1 for names in checked.values()))
        return dict(result, status='passed' if ok else 'target_unmatched',
                    expected=sorted(observed), checked=checked, axioms=sorted(rec['axioms']),
                    differences=dict(rec['differences']), namespace_mapping=dict(rec['renamed']))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--ids',nargs='+')
    parser.add_argument('--stack-kb', type=int, help='Lean worker thread stack size in KiB')
    parser.add_argument('--work-dir', type=Path, default=ROOT / '.workspace' / 'reference-type-checks')
    args = parser.parse_args()
    work = args.work_dir.resolve()
    work.mkdir(exist_ok=True,parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS='2')
    env['LEAN_PATH'] = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True,cwd=ROOT).strip()
    marker = work / 'BenchmarkTarget.olean'
    subprocess.run(['lean','--root=evaluation','-o',str(marker),'evaluation/BenchmarkTarget.lean'],
                   cwd=ROOT,env=env,check=True)
    env['LEAN_PATH'] = str(work) + os.pathsep + env['LEAN_PATH']
    rows = [r for r in gen_index.collect() if not args.ids or r['id'] in args.ids]
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open('w') as out, concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        futures = [pool.submit(verify,r,work,env,args.stack_kb) for r in rows]
        for future in concurrent.futures.as_completed(futures):
            print(json.dumps(future.result(),ensure_ascii=False,sort_keys=True),file=out,flush=True)

if __name__ == '__main__':
    main()
