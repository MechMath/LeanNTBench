"""Check an extracted export end to end against an existing immutable release image."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('export', type=Path)
    ap.add_argument('--image', required=True)
    args = ap.parse_args()
    root = args.export.resolve()
    subprocess.run([sys.executable,'scripts/release.py','check'],cwd=root,check=True)
    temp = root / '.workspace'
    temp.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=temp) as d:
        submission = Path(d) / 'submission.json'
        results = Path(d) / 'results.jsonl'
        submission.write_text(json.dumps({'problem_id':'NT-0071','proofs':['by infer_instance']}))
        output = subprocess.check_output([sys.executable,'scripts/grade.py',str(submission),'--image',args.image],
                                         cwd=root,text=True)
        verdict = json.loads(output)
        assert verdict['status']=='passed' and verdict['passed']
        results.write_text(output)
        scores = json.loads(subprocess.check_output([sys.executable,'scripts/score.py',str(results)],cwd=root,text=True))
        assert (scores['overall']['passed'],scores['overall']['submitted'],scores['overall']['problems'])==(1,1,474)
        print(json.dumps({'verdict':verdict,'score':scores['overall']},sort_keys=True))
if __name__=='__main__':
    main()
