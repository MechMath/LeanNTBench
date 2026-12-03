"""Minimal structural reader for the problem .lean files.

Not a Lean parser -- it only needs to find top-level declaration boundaries so we
can (a) tell target statements from helper lemmas and (b) rename the outer
namespace at accept time.  Everything semantic is left to the compiler.
"""

from __future__ import annotations

import re

DECL_RE = re.compile(
    r"^(?P<kw>(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]*\]\s*)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|instance|example))\s+"
    r"(?P<name>[^\W\d][\w.']*)?",
    re.M,
)
NAMESPACE_RE = re.compile(r"^namespace\s+([^\s]+)\s*$", re.M)
SORRY_RE = re.compile(r"\bsorry\b|\badmit\b")


def strip_comments_and_strings(src: str) -> str:
    """Blank out block comments, line comments and string literals, preserving offsets."""
    out = list(src)
    i, n = 0, len(src)
    depth = 0
    while i < n:
        two = src[i:i + 2]
        if depth == 0 and two == "--":
            j = src.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
        elif two == "/-":
            depth += 1
            out[i] = out[i + 1] = " "
            i += 2
        elif two == "-/" and depth:
            depth -= 1
            out[i] = out[i + 1] = " "
            i += 2
        elif depth:
            if src[i] != "\n":
                out[i] = " "
            i += 1
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            for k in range(i, min(j + 1, n)):
                if src[k] != "\n":
                    out[k] = " "
            i = j + 1
        else:
            i += 1
    return "".join(out)


def declarations(src: str) -> list[dict]:
    """Top-level declarations, each with its source span and whether it is `sorry`d."""
    clean = strip_comments_and_strings(src)
    hits = list(DECL_RE.finditer(clean))
    decls = []
    for idx, m in enumerate(hits):
        end = hits[idx + 1].start() if idx + 1 < len(hits) else len(clean)
        body = clean[m.end():end]
        decls.append({
            "kind": m.group("kw").split()[-1],
            "attrs": "@[" in m.group("kw"),
            "name": m.group("name"),
            "start": m.start(),
            "end": end,
            "sorry": bool(SORRY_RE.search(body)),
        })
    return decls


def targets(src: str) -> list[str]:
    """Everything the file leaves to be proved -- every `sorry`d declaration.

    Not just theorems.  A `sorry`d instance is a real proof obligation and often a
    genuine part of the exercise: in Murty & Esmonde 7.6.23, `Q(sqrt(-11))` is only a
    number field because `X^2 + 11` is irreducible, so proving that IS part of the
    problem, not scaffolding around it.

    The rule this enforces is not "one target per problem" -- 26% of the corpus has
    several.  It is that no `sorry` may be invisible: every one is either listed here,
    so a solver is asked to close it and a grader can account for it, or it does not
    belong in the file.

    Helper lemmas copied from a source book's shared preamble are proved, so they
    carry no `sorry` and are correctly excluded.

    Anonymous declarations (`instance : Fact ... where out := sorry` binds no name)
    are numbered per kind, so they can be listed and counted without renaming them.
    """
    out, anon = [], {}
    for d in declarations(src):
        if not d["sorry"]:
            continue
        if d["name"]:
            out.append(d["name"])
        else:
            anon[d["kind"]] = anon.get(d["kind"], 0) + 1
            out.append(f"{d['kind']}#{anon[d['kind']]}")
    return out


def docstring(src: str, name: str) -> str | None:
    """The `/-- ... -/` doc comment immediately preceding declaration `name`.

    This is where the informal statement lives -- for the imported problems it is
    the source text quoted verbatim -- so it is what a reviewer needs to compare the
    Lean against.  Offsets from `declarations` index the ORIGINAL source (the comment
    stripper preserves them), so we can search backwards in the original text.
    """
    for decl in declarations(src):
        if decl["name"] != name:
            continue
        head = src[:decl["start"]]
        close = head.rfind("-/")
        if close < 0:
            return None
        # Only count it as this declaration's docstring if nothing but whitespace
        # (and attributes) sits between the comment and the declaration.
        between = head[close + 2:]
        if between.strip() and not between.strip().startswith("@["):
            return None
        open_ = head.rfind("/--", 0, close)
        if open_ < 0:
            return None
        return head[open_ + 3:close].strip()
    return None


def outer_namespace(src: str) -> str | None:
    m = NAMESPACE_RE.search(strip_comments_and_strings(src))
    return m.group(1) if m else None


def has_forbidden_decls(src: str) -> list[str]:
    """`axiom` / `opaque` / `native_decide` have no place in a statement benchmark."""
    clean = strip_comments_and_strings(src)
    found = []
    for pat, label in (
        (r"^\s*axiom\s", "axiom"),
        (r"^\s*opaque\s", "opaque"),
        (r"\bnative_decide\b", "native_decide"),
        (r"@\[implemented_by", "implemented_by"),
    ):
        if re.search(pat, clean, re.M):
            found.append(label)
    return found
