"""C13: cross-check the Lean spine's declaration names against the actual
Lean source -- do the named declarations exist, and is each node's kind realized
by a declaration of the matching Lean kind (definition vs theorem)?

This is the strongest machine-checkable consistency guarantee between paper and
Lean that needs no proof-assistant run and no LLM: it catches renamed/removed
declarations and definition<->theorem drift.  It does NOT (and cannot, without
an LLM/human) check that the two statements *mean* the same thing -- that is the
specification gap.

The scan is a heuristic over source text (no Lean toolchain required): it tracks
namespace/section nesting and recognizes top-level declaration headers.
Macro-generated declarations are invisible to it, so "not found" is a warning,
not an error.
"""
from __future__ import annotations

import os
import re
from typing import Dict, List

from .model import Finding

# Declaration keywords -> Lean kind.
_DEF_KW = ("def", "abbrev", "instance", "structure", "inductive", "class",
           "opaque", "axiom")
_THM_KW = ("theorem", "lemma")
_KW = "|".join(_DEF_KW + _THM_KW)

# Modifiers that may precede the keyword (all at column 0, after any \attr line).
_MOD = r"(?:noncomputable|partial|unsafe|protected|private|scoped|local|nonrec)\s+"
_DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"                 # optional leading attribute(s)
    r"(?:" + _MOD + r")*"
    r"(?P<kw>" + _KW + r")\s+"
    r"(?P<name>«[^»]+»|[A-Za-z_][\w'.]*)"
)
_NS_RE = re.compile(r"^namespace\s+([\w.]+)")
_END_RE = re.compile(r"^end(?:\s+([\w.]+))?\s*$")
_SECTION_RE = re.compile(r"^section\b(?:\s+([\w.]+))?")

# Node kinds that name a stated result expect a Lean theorem/lemma; everything
# else expects a def-like declaration.
_THM_NODE_KINDS = {"theorem", "lemma", "proposition", "corollary", "claim", "conjecture"}


def _lean_kind(kw: str) -> str:
    return "thm" if kw in _THM_KW else "def"


def _strip_comments(line: str, depth: int):
    """Remove ``/- ... -/`` (nestable, incl. ``/-- -/`` docstrings) and ``--``
    line comments.  `depth` carries the open block-comment depth across lines."""
    out, i = [], 0
    while i < len(line):
        two = line[i:i + 2]
        if depth > 0:
            if two == "-/":
                depth -= 1; i += 2
            elif two == "/-":
                depth += 1; i += 2
            else:
                i += 1
            continue
        if two == "/-":
            depth += 1; i += 2
        elif two == "--":
            break
        else:
            out.append(line[i]); i += 1
    return "".join(out), depth


def _scan_file(path: str, index: Dict[str, str]) -> None:
    try:
        text = open(path, encoding="utf-8").read()
    except OSError:
        return
    stack: List[str] = []   # 'ns:Name' for namespaces, 'sec' / 'sec:Name' for sections
    depth = 0
    for raw in text.splitlines():
        line, depth = _strip_comments(raw, depth)
        if not line.strip():
            continue
        m = _NS_RE.match(line)
        if m:
            stack.append("ns:" + m.group(1))
            continue
        if _SECTION_RE.match(line):
            nm = _SECTION_RE.match(line).group(1)
            stack.append("sec:" + nm if nm else "sec")
            continue
        m = _END_RE.match(line)
        if m:
            if stack:
                stack.pop()
            continue
        m = _DECL_RE.match(line)
        if m:
            prefix = ".".join(e[3:] for e in stack if e.startswith("ns:"))
            name = m.group("name")
            fqn = f"{prefix}.{name}" if prefix else name
            # First definition wins; don't let a later re-decl clobber the kind.
            index.setdefault(fqn, _lean_kind(m.group("kw")))


def index_lean_decls(lean_dir: str) -> Dict[str, str]:
    """Map fully-qualified declaration name -> 'def' | 'thm' by scanning the
    ``.lean`` sources under `lean_dir` (skipping ``.lake``)."""
    index: Dict[str, str] = {}
    for root, dirs, files in os.walk(lean_dir):
        if ".lake" in root.split(os.sep):
            dirs[:] = []
            continue
        for fn in files:
            if fn.startswith("span_deps_"):
                continue
            if fn.endswith(".lean"):
                _scan_file(os.path.join(root, fn), index)
    return index


def check_lean_decls(lean_nodes, lean_dir) -> List[Finding]:
    """C13: every ledger/Lean-node declaration must exist in the Lean source,
    and each node's kind must be backed by >=1 declaration of the matching Lean
    kind."""
    if not lean_dir or not os.path.isdir(lean_dir):
        return [Finding("C13", "info", f"lean source dir not found ({lean_dir}); decl check skipped")]
    index = index_lean_decls(lean_dir)
    if not index:
        return [Finding("C13", "info", f"no Lean declarations found under {lean_dir}; decl check skipped")]

    findings: List[Finding] = []
    total = found = 0
    for n in lean_nodes:
        if not n.id:
            continue
        cats = []
        for d in n.decls:
            total += 1
            cat = index.get(d)
            if cat is None:
                findings.append(Finding("C13", "warn",
                    f"{n.id}: lean decl '{d}' not found in source (renamed/removed, or macro-generated)", n.id))
            else:
                found += 1
                cats.append(cat)
        want = "thm" if n.kind in _THM_NODE_KINDS else "def"
        if cats and want not in cats:
            have = ", ".join(sorted(set(cats)))
            findings.append(Finding("C13", "warn",
                f"{n.id}: a '{n.kind}' should be backed by a Lean {want}, but its decls are {{{have}}}", n.id))

    if not any(f.severity == "warn" for f in findings):
        findings.append(Finding("C13", "info",
            f"all {found} named lean decls resolve in source; node kinds consistent"))
    return findings
