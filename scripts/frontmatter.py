"""Read/write the `@problem` front-matter block carried by every problem file.

The .lean file is the single source of truth for problem metadata;
`metadata/problems.jsonl` is generated from it (scripts/gen_index.py).
This replaces the external spreadsheet used by LeanANT, so CI can validate it.

Format -- a plain block comment at the very top of the file, before `import`:

    /- @problem
    id:         NT-0217
    book:       Neukirch_IV
    source:     Neukirch, Algebraic Number Theory, Ch. IV, Exercise 6.11
    difficulty: hard
    origin:     NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex11.lean
    status:     staging
    targets:    statement
    interface:  none
    issue:
    -/
"""

from __future__ import annotations

import re
from pathlib import Path

BLOCK_RE = re.compile(r"\A/-\s*@problem\s*\n(.*?)^-/\s*\n", re.S | re.M)

FIELDS = [
    "id",          # NT-0001 .. NT-9999, immutable once assigned
    "book",        # Staging/<book>/ directory name
    "source",      # human-readable citation
    "difficulty",  # easy | medium | hard
    "origin",      # provenance: <repo>@<commit>:<path>, or "human" for the seed set
    "status",      # staging | accepted | rejected
    "targets",     # comma-separated declaration names that ARE the problem
    "interface",   # none | conditional -- `conditional` means the statement is proved
                   # only relative to a `structure` of assumed facts, because the objects
                   # it talks about are absent from Mathlib. NOT `axiom`: the assumptions
                   # are a hypothesis of the theorem, so they never enter the environment
                   # and never show up in `#print axioms`.
    "issue",       # THIS repo's tracking issue; empty means make_issues.py should open one
    "upstream",    # where the problem came from upstream (issue/PR); provenance only
    "reviewed_by", # GitHub handles of the approving expert(s); required once accepted
    "defects",     # known blocking defects, comma-separated; MUST be empty to accept
    "source_correction", # historical repair explanation, not a blocking defect
    "statement_dependencies", # statement construction modules
    "legacy_interface", # original interface spelling retained during migration
]

# `reviewed_by` is empty while a problem is staged, so it is only enforced on accept.
OPTIONAL_UNTIL_ACCEPTED = {"reviewed_by"}
ALWAYS_OPTIONAL = {"defects", "upstream", "source_correction",
                   "statement_dependencies", "legacy_interface"}

# A staged problem may declare a known defect: `scan` then reports it instead of
# failing, so one bad problem does not block every unrelated PR -- but the defect
# stays visible in the index and blocks acceptance until it is fixed.
DEFECT_CODES = {
    # A sorry that is not listed in `targets`. Not a defect in the Lean sense -- the
    # fix is usually to list it, since an instance like `Fact (Irreducible (X^2+11))`
    # is a genuine part of its exercise, not scaffolding.
    "undeclared-sorry",
    # The file contains its own complete proof, so it cannot serve as a problem.
    "ships-proof",
}

# `in-review` is the state a problem is in from the moment its review PR is opened
# until a maintainer stamps it after merge.  It exists because `accepted` would be a
# lie there: the file is already in Bench/ shape, but nobody has certified it yet, and
# `reviewed_by` is empty by design.  Without this state the gate and the PR generator
# contradict each other and every review PR fails CI.
STATUSES = {"staging", "in-review", "accepted", "rejected"}
# `unrated` is not a cop-out: the Murty & Esmonde seed set ships with no curator
# rating, and inventing one would be worse than recording its absence.
DIFFICULTIES = {"easy", "medium", "hard", "unrated"}
# `conditional`: the target is a consequence of an explicit `structure` of assumed
# facts, bound as a hypothesis. The name is deliberately not "axiomatized" -- that
# read as "uses `axiom`", which no problem in this repo does.
INTERFACES = {"none", "conditional", "concrete"}

# Compatibility for published headers. This records historical repair claims;
# it does not certify the repairs or change their review status.
LEGACY_CORRECTIONS = {
    "NT-0339": "corrected-source-missing-separability",
    "NT-0299": "printed global transitivity and unramified decomposition-field claims corrected",
    "NT-0302": "corrected-source-completion-and-norm-weight",
    "NT-0305": "corrected-source-integral-unit-rescaling",
}
LEGACY_MODULE_INTERFACES = {
    "Common.EllipticCurve.CurveMorphismDegree",
    "Common.EllipticCurve.CurveFiberIdeal, Common.EllipticCurve.CurveMorphismDegrees",
    "Common.NumberField.IdealNumbers",
}


class FrontMatterError(ValueError):
    pass


def parse(text: str) -> dict[str, object]:
    m = BLOCK_RE.match(text)
    if not m:
        raise FrontMatterError("missing `/- @problem ... -/` block at top of file")
    meta: dict[str, object] = {}
    previous = None
    for lineno, line in enumerate(m.group(1).splitlines(), start=2):
        if not line.strip():
            continue
        if (previous in {"defects", "source_correction"} and line[:1].isspace()
                and not re.match(r"\s*[a-z_]+:", line)):
            meta[previous] = str(meta[previous]) + "\n" + line.strip()
            continue
        if ":" not in line:
            raise FrontMatterError(f"line {lineno}: expected `key: value`, got {line!r}")
        key, _, value = line.partition(":")
        key, value = key.strip(), value.strip()
        if key not in FIELDS:
            raise FrontMatterError(f"line {lineno}: unknown field {key!r}")
        if key in meta:
            raise FrontMatterError(f"line {lineno}: duplicate field {key!r}")
        meta[key] = value
        previous = key
    defect = str(meta.get("defects", ""))
    historical = LEGACY_CORRECTIONS.get(str(meta.get("id"))) == defect
    historical = historical or (
        meta.get("id") in {"NT-0319", "NT-0358"}
        and defect.startswith("2026-10-22 statement repair:")
        and "Repaired to" in defect)
    if historical and defect:
        meta["source_correction"] = defect
        meta["defects"] = ""
    interface = meta.get("interface")
    if interface in LEGACY_MODULE_INTERFACES:
        meta["legacy_interface"] = interface
        meta["statement_dependencies"] = interface
        meta["interface"] = "concrete"
    meta["targets"] = [t.strip() for t in str(meta.get("targets", "")).split(",") if t.strip()]
    meta["defects"] = [d.strip() for d in str(meta.get("defects", "")).split(",") if d.strip()]
    return meta


def render(meta: dict[str, object]) -> str:
    width = max(len(f) for f in FIELDS) + 2
    lines = ["/- @problem"]
    for field in FIELDS:
        if field in ALWAYS_OPTIONAL and field not in meta:
            continue
        value = meta.get(field, "")
        if isinstance(value, list):
            value = ", ".join(value)
        value = str(value).replace("\n", "\n" + " " * width)
        lines.append(f"{(field + ':').ljust(width)}{value}".rstrip())
    lines.append("-/")
    return "\n".join(lines) + "\n"


def strip(text: str) -> str:
    """Return the file body with the front-matter block removed."""
    m = BLOCK_RE.match(text)
    return text[m.end():] if m else text


def attach(text: str, meta: dict[str, object]) -> str:
    return render(meta) + strip(text)


def validate(meta: dict[str, object], path: Path) -> list[str]:
    """Return a list of human-readable problems; empty means valid."""
    errors = []
    for field in FIELDS:
        if field in meta:
            continue
        if field in ALWAYS_OPTIONAL:
            continue
        if field in OPTIONAL_UNTIL_ACCEPTED and meta.get("status") != "accepted":
            continue
        errors.append(f"missing field `{field}`")
    if meta.get("status") == "in-review" and meta.get("reviewed_by"):
        errors.append("in-review problems must not claim `reviewed_by` -- it is stamped "
                      "from the merged PR's approvers by scripts/post_merge.py")
    for code in meta.get("defects", []) or []:
        if code not in DEFECT_CODES:
            errors.append(f"unknown defect code {code!r}; expected one of {sorted(DEFECT_CODES)}")
    if meta.get("status") == "accepted":
        if meta.get("defects"):
            errors.append(f"cannot accept a problem with declared defects: "
                          f"{', '.join(meta['defects'])}")
        if not meta.get("reviewed_by"):
            errors.append("accepted problems must record `reviewed_by`")
        # Two approvals for conditional statements: a single reviewer is not enough to
        # rule out an interface field that quietly restates the conclusion.
        if meta.get("interface") == "conditional":
            approvers = [a for a in str(meta.get("reviewed_by", "")).split() if a]
            if len(approvers) < 2:
                errors.append("interface: conditional requires two approvers in `reviewed_by`")
    if not re.fullmatch(r"NT-\d{4}", str(meta.get("id", ""))):
        errors.append(f"id {meta.get('id')!r} is not of the form NT-0001")
    if meta.get("difficulty") not in DIFFICULTIES:
        errors.append(f"difficulty {meta.get('difficulty')!r} not in {sorted(DIFFICULTIES)}")
    if meta.get("status") not in STATUSES:
        errors.append(f"status {meta.get('status')!r} not in {sorted(STATUSES)}")
    if meta.get("interface") not in INTERFACES:
        errors.append(f"interface {meta.get('interface')!r} not in {sorted(INTERFACES)}")
    if not meta.get("targets"):
        errors.append("`targets` is empty -- every problem must name at least one target")
    if not meta.get("origin"):
        errors.append("`origin` is empty -- provenance is required")

    # Layout is difficulty-first: Bench/<difficulty>/ and Staging/<difficulty>/.
    # `book` stays a metadata field (and a GitHub label) rather than a directory, so
    # review can still be batched per book without the layout committing to it.
    parts = path.parts
    for root, want in (("Staging", {"staging"}), ("Bench", {"in-review", "accepted"})):
        if root not in parts:
            continue
        if meta.get("status") not in want:
            errors.append(
                f"file is under {root}/ but status is {meta.get('status')!r} "
                f"(expected one of {sorted(want)})")
        i = parts.index(root)
        if len(parts) > i + 1 and parts[i + 1] != meta.get("difficulty"):
            errors.append(
                f"difficulty {meta.get('difficulty')!r} != directory {parts[i + 1]!r}")
    return errors


def load(path: Path) -> dict[str, object]:
    meta = parse(path.read_text(encoding="utf-8"))
    errors = validate(meta, path)
    if errors:
        raise FrontMatterError(f"{path}: " + "; ".join(errors))
    return meta
