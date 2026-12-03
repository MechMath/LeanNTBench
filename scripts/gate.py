#!/usr/bin/env python3
"""Mechanical gates.  Everything a machine can decide runs here, so human
reviewers spend their time only on the one thing a machine cannot decide:
whether the Lean statement means what the book means.

    python3 scripts/gate.py frontmatter          # metadata well-formed, ids unique
    python3 scripts/gate.py scan                 # sorry accounting; no axiom/opaque
    python3 scripts/gate.py dedup                # no duplicate statements
    python3 scripts/gate.py guard                # accepted statements unchanged
    python3 scripts/release.py freeze            # explicitly establish a reviewed source baseline
    python3 scripts/gate.py check  [files...]    # compile, one file at a time
    python3 scripts/gate.py trivial [files...]   # flag statements a tactic closes
    python3 scripts/gate.py all                  # every text-level gate
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import frontmatter  # noqa: E402
import leanparse  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
SNAPSHOT = ROOT / "snapshots" / "bench.json"

# Tactics tried against a target statement.  Anything a 30-second automated
# attempt closes is not a benchmark problem.
PROBE_TACTICS = "first | decide | norm_num | simp_all | aesop | exact?"


def problem_files(paths: list[str] | None = None) -> list[Path]:
    """Always absolute: callers (CI, `git diff`) pass repo-relative paths."""
    if paths:
        return [(Path(p) if Path(p).is_absolute() else ROOT / p).resolve()
                for p in paths if p.endswith(".lean")]
    return sorted(ROOT.glob("Bench/*/*.lean"))


def fail(msg: str) -> None:
    print(f"  FAIL {msg}")


# ---------------------------------------------------------------- frontmatter

def gate_frontmatter(files: list[Path]) -> int:
    errors = 0
    seen_ids: dict[str, Path] = {}
    for path in files:
        try:
            meta = frontmatter.parse(path.read_text(encoding="utf-8"))
        except frontmatter.FrontMatterError as exc:
            fail(f"{path.relative_to(ROOT)}: {exc}")
            errors += 1
            continue
        for problem in frontmatter.validate(meta, path):
            fail(f"{path.relative_to(ROOT)}: {problem}")
            errors += 1
        pid = str(meta.get("id"))
        if pid in seen_ids:
            fail(f"{path.relative_to(ROOT)}: id {pid} already used by "
                 f"{seen_ids[pid].relative_to(ROOT)}")
            errors += 1
        seen_ids[pid] = path
    print(f"frontmatter: {len(files)} files, {errors} error(s)")
    return errors


# ----------------------------------------------------------------------- scan

def gate_scan(files: list[Path]) -> int:
    """`targets` must be exactly the set of `sorry`d declarations, and no file may
    introduce an axiom, an opaque, or native_decide.

    The invariant is accounting, not cardinality: a problem may have any number of
    targets (26% of the corpus has more than one), but every `sorry` must be declared.
    An undeclared one is invisible -- the solver is never asked to close it and the
    grader cannot attribute the resulting `sorryAx`. A `sorry`d instance is a
    perfectly good target; it is only a problem when it is not listed.

    A STAGED problem may declare a defect code in its front-matter, in which case the
    matching finding is reported as known instead of failing -- one bad problem must
    not block every unrelated PR.  Accepted problems get no such tolerance:
    `frontmatter.validate` refuses to accept anything with a non-empty `defects`.
    """
    errors, known = 0, 0
    for path in files:
        src = path.read_text(encoding="utf-8")
        meta = frontmatter.parse(src)
        body = frontmatter.strip(src)
        rel = path.relative_to(ROOT)
        declared_defects = set(meta.get("defects") or [])
        staged = meta.get("status") == "staging"

        def report(code: str, msg: str) -> None:
            nonlocal errors, known
            if staged and code in declared_defects:
                print(f"  known [{code}] {rel}")
                known += 1
            else:
                fail(f"{rel}: {msg}")
                errors += 1

        declared = set(meta["targets"])
        actual = set(leanparse.targets(body))
        for missing in sorted(declared - actual):
            report("ships-proof",
                   f"`{missing}` is listed in `targets` but carries no sorry -- "
                   "either it is already proved (so it is not a problem) or the name "
                   "is wrong")
        for extra in sorted(actual - declared):
            report("undeclared-sorry",
                   f"`{extra}` carries a sorry but is not listed in `targets` -- "
                   "an unlisted obligation is invisible to both solver and grader")

        for forbidden in leanparse.has_forbidden_decls(body):
            fail(f"{rel}: forbidden `{forbidden}`")
            errors += 1
    suffix = f", {known} known defect(s)" if known else ""
    print(f"scan: {len(files)} files, {errors} error(s){suffix}")
    return errors


# ---------------------------------------------------------------------- dedup

def _statement_fingerprint(body: str, name: str) -> str | None:
    """Normalised text of a declaration's signature, for duplicate detection."""
    for decl in leanparse.declarations(body):
        if decl["name"] == name:
            sig = body[decl["start"]:decl["end"]]
            sig = sig.split(":=")[0]
            sig = re.sub(r"\s+", " ", sig).strip()
            sig = re.sub(r"^\S+\s+\S+\s*", "", sig)  # drop `theorem <name>`
            return hashlib.sha256(sig.encode()).hexdigest()[:16]
    return None


def gate_dedup(files: list[Path]) -> int:
    groups: dict[str, list[str]] = defaultdict(list)
    for path in files:
        src = path.read_text(encoding="utf-8")
        meta = frontmatter.parse(src)
        body = frontmatter.strip(src)
        for target in meta["targets"]:
            # Only compare signatures with an unambiguous terminal proof hole.
            # Splitting at the first := truncates let/letI and typed existentials.
            fp = None
            for decl in leanparse.declarations(body):
                if decl["name"] != target:
                    continue
                span = leanparse.strip_comments_and_strings(body[decl["start"]:decl["end"]])
                hole = re.search(r":=\s*(?:by\s+)?(?:sorry|admit)\b", span)
                if hole:
                    sig = re.sub(r"\s+", " ", span[:hole.start()]).strip()
                    sig = re.sub(r"^\S+\s+\S+\s*", "", sig)
                    fp = hashlib.sha256(sig.encode()).hexdigest()
            if fp:
                groups[fp].append(f"{meta['id']}:{target}")
    errors = 0
    for fp, members in groups.items():
        if len(members) > 1:
            fail(f"duplicate statement across {', '.join(members)}")
            errors += 1
    print(f"dedup: {sum(len(v) for v in groups.values())} targets, {errors} collision(s)")
    return errors


# ---------------------------------------------------------------------- guard

def _bench_snapshot() -> dict[str, str]:
    snap: dict[str, str] = {}
    for path in sorted(ROOT.glob("Bench/*/*.lean")):
        src = path.read_text(encoding="utf-8")
        meta = frontmatter.parse(src)
        if meta.get("status") != "accepted":
            continue          # in-review statements are not frozen yet
        body = frontmatter.strip(src)
        for target in meta["targets"]:
            fp = _statement_fingerprint(body, target)
            if fp:
                snap[f"{meta['id']}:{target}"] = fp
    return snap


def gate_legacy_guard(update: bool) -> int:
    """Once a statement is accepted its text is frozen.  Without this, anyone can
    weaken an accepted statement later to make a proof go through -- the single
    most damaging thing that can happen to a statement-level benchmark."""
    current = _bench_snapshot()
    if update:
        SNAPSHOT.parent.mkdir(parents=True, exist_ok=True)
        SNAPSHOT.write_text(json.dumps(current, indent=2, sort_keys=True) + "\n")
        print(f"guard: snapshot updated, {len(current)} accepted statement(s)")
        return 0
    if not SNAPSHOT.exists():
        if current:
            fail(f"{len(current)} accepted statement(s) in Bench/ but no snapshot -- "
                 "run `gate.py guard --update`")
            return 1
        print("guard: Bench/ is empty -- nothing to protect yet")
        return 0
    recorded = json.loads(SNAPSHOT.read_text())
    errors = 0
    for key, fp in recorded.items():
        if key not in current:
            fail(f"accepted statement {key} disappeared from Bench/")
            errors += 1
        elif current[key] != fp:
            fail(f"accepted statement {key} was modified after acceptance")
            errors += 1
    print(f"guard: {len(recorded)} accepted statement(s), {errors} violation(s)")
    return errors


def gate_guard(update: bool) -> int:
    # Preserve historical snapshots; the complete source baseline is independent
    # of review-status labels and includes the definitions giving targets meaning.
    import release
    if update:
        fail("use release.py freeze explicitly; freezing does not confer approval")
        return 1
    try:
        manifest = release.check()
        print(f"guard: {len(manifest['problems'])} problems and all Common source files frozen")
        return 0
    except (ValueError, OSError) as exc:
        fail(str(exc))
        return 1


# ---------------------------------------------------------------------- check

def _lean_check(path: Path) -> tuple[Path, int, str]:
    # NTBENCH_LEAN_PATH (see scripts/leanenv.sh) points at an existing Mathlib build,
    # so a developer need not build Mathlib again in this repo.  Without it we fall
    # back to `lake env lean`, which is what CI uses.
    if "NTBENCH_LEAN_PATH" in os.environ:
        sys.path.insert(0, str(Path(__file__).parent))
        import batchcheck
        lean, env = batchcheck.lean_env()
        cmd, kwargs = [lean, str(path)], {"env": env}
    else:
        cmd, kwargs = ["lake", "env", "lean", str(path)], {}
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, **kwargs)
    return path, proc.returncode, proc.stdout + proc.stderr


def gate_check(files: list[Path], jobs: int) -> int:
    """Staged problems are compiled ONE AT A TIME, never as a library.

    The imported files each carry a copy of their source book's shared preamble,
    so 231 fully-qualified declarations collide across files.  Standalone
    compilation is the contract the upstream benchmark actually verified, and it
    is what this gate enforces.  (Bench/ is different: accept.py normalises the
    namespace, so Bench IS a library and `lake build` covers it.)
    """
    errors = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for path, code, output in pool.map(_lean_check, files):
            rel = path.relative_to(ROOT)
            real = [ln for ln in output.splitlines() if ": error:" in ln]
            warns = [ln for ln in output.splitlines()
                     if "declaration uses 'sorry'" in ln]
            if code != 0 or real:
                fail(f"{rel}: {len(real)} error(s)")
                for line in real[:3]:
                    print(f"       {line}")
                errors += 1
            elif not warns:
                fail(f"{rel}: compiled but emitted no sorry warning -- "
                     "is anything actually left to prove?")
                errors += 1
    print(f"check: {len(files)} files, {errors} failure(s)")
    return errors


# -------------------------------------------------------------------- trivial

def gate_trivial(files: list[Path], jobs: int) -> int:
    """Replace each target's `sorry` with an automation cascade and recompile.

    Whatever `decide`/`norm_num`/`simp_all`/`aesop`/`exact?` closes on its own is
    not a benchmark problem.  Done by text mutation on a throwaway copy, so no
    Lean metaprogramming and no change to the file under review.
    """
    jobs_list: list[tuple[Path, str, Path]] = []
    tmpdir = Path(tempfile.mkdtemp(prefix="ntbench-trivial-"))
    for path in files:
        src = path.read_text(encoding="utf-8")
        meta = frontmatter.parse(src)
        body = frontmatter.strip(src)
        for target in meta["targets"]:
            for decl in leanparse.declarations(body):
                if decl["name"] != target:
                    continue
                span = body[decl["start"]:decl["end"]]
                mutated = span.replace("sorry", f"({PROBE_TACTICS})", 1)
                probe = tmpdir / f"{meta['id']}_{target}.lean"
                probe.write_text(body[:decl["start"]] + mutated + body[decl["end"]:],
                                 encoding="utf-8")
                jobs_list.append((path, target, probe))

    flagged = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for (path, target, _), (_, code, output) in zip(
            jobs_list, pool.map(_lean_check, [p for _, _, p in jobs_list])
        ):
            if code == 0 and ": error:" not in output:
                fail(f"{path.relative_to(ROOT)}: `{target}` is closed by automation "
                     "-- too easy to be a benchmark problem")
                flagged += 1
    print(f"trivial: {len(jobs_list)} targets probed, {flagged} flagged")
    return flagged


# ----------------------------------------------------------------------- main

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("gate", choices=["frontmatter", "scan", "dedup", "guard",
                                     "check", "trivial", "all", "legacy-guard"])
    ap.add_argument("files", nargs="*")
    ap.add_argument("--update", action="store_true", help="legacy-guard only: rewrite the historical signature snapshot")
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()

    files = problem_files(args.files)
    if args.gate == "frontmatter":
        return min(gate_frontmatter(files), 1)
    if args.gate == "scan":
        return min(gate_scan(files), 1)
    if args.gate == "dedup":
        return min(gate_dedup(files), 1)
    if args.gate == "legacy-guard":
        return min(gate_legacy_guard(args.update), 1)
    if args.gate == "guard":
        return min(gate_guard(args.update), 1)
    if args.gate == "check":
        return min(gate_check(files, args.jobs), 1)
    if args.gate == "trivial":
        return min(gate_trivial(files, args.jobs), 1)
    total = gate_frontmatter(files)
    if total:
        print("FAIL: invalid metadata; remaining gates skipped")
        return 1
    total += gate_scan(files) + gate_dedup(files) + gate_guard(False)
    print(f"\n{'PASS' if total == 0 else 'FAIL'}: {total} problem(s) "
          "(text-level gates only; `check` and `trivial` need a Lean toolchain)")
    return min(total, 1)


if __name__ == "__main__":
    raise SystemExit(main())
