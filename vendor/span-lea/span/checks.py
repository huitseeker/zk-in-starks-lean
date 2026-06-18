"""span's verification suite (see CHECKS.md).

run_checks() is pure (no I/O).  check_latex_compiles() shells out to pdflatex and
is therefore optional.
"""
from __future__ import annotations

import os
import re
import subprocess
from collections import defaultdict
from typing import Dict, List, Set, Tuple

from .model import Finding, kinds_compatible
from .paper_parser import _kind_from_label

_STRONG_ENV_KINDS = {"theorem", "proposition", "claim", "conjecture"}
_LIGHT_ENV_KINDS = {
    "lemma", "definition", "example", "notation", "convention", "assumption", "axiom",
}


def _where(obj):
    src = f"{obj.source}:" if getattr(obj, "source", None) else ""
    return f"{src}line {obj.line}"


def _source_aliases(source):
    if not source:
        return set()
    base = os.path.basename(source)
    stem = os.path.splitext(base)[0]
    return {source, base, stem}


def _lean_indexes(lean_nodes):
    by_id = defaultdict(list)
    for n in lean_nodes:
        if not n.id:
            continue
        by_id[n.id].append(n)
    return by_id


def _entry_nodes(entry, lean_nodes):
    allowed_sources = set(getattr(entry, "lean_sources", []) or [])
    out = []
    for n in lean_nodes:
        if n.id in entry.lean_ids and (
            not allowed_sources or getattr(n, "source", None) in allowed_sources
        ):
            out.append(n)
    return out


def _transitive_prereqs_from_edges(ids: List[str], edges: Set[Tuple[str, str]]) -> Dict[str, Set[str]]:
    """For each owner id, return all transitive prerequisites.

    Edges are oriented prerequisite -> dependent.
    """
    by_dep: Dict[str, Set[str]] = {i: set() for i in ids}
    id_set = set(ids)
    for q, p in edges:
        if q in id_set and p in id_set and q != p:
            by_dep[p].add(q)
    memo: Dict[str, Set[str]] = {}

    def go(owner: str) -> Set[str]:
        if owner in memo:
            return memo[owner]
        memo[owner] = set()  # cycle guard
        acc = set(by_dep.get(owner, set()))
        for q in list(acc):
            acc |= go(q)
        memo[owner] = acc
        return acc

    return {owner: go(owner) for owner in ids}


def analyze_order_from_edges(paper_objs, entries, stmt_edges, proof_edges=None) -> dict:
    """Compare paper order to native paper-facing dependency edges.

    Returns a dict with:
      doc        paper-object ids (those with lean refs) in document order
      topo       a dependency-respecting order (linear extension, doc-order tiebreak)
      stmt_bad   {P: [Q,...]}  P precedes Q but its STATEMENT depends on Q (violation)
      proof_bad  {P: [Q,...]}  P precedes Q but depends on Q only via proofs (forward decl)
    """
    entry_by_pid = {pid: e for e in entries for pid in e.paper_ids}
    ids = [
        o.id for o in paper_objs
        if o.id in entry_by_pid and entry_by_pid[o.id].span_status != "paper_half"
    ]
    pos = {p: i for i, p in enumerate(ids)}
    stmt_edges = set(stmt_edges or set())
    proof_edges = set(proof_edges or set())
    stmt_deps = _transitive_prereqs_from_edges(ids, stmt_edges)
    full_deps = _transitive_prereqs_from_edges(ids, stmt_edges | proof_edges)

    stmt_bad, proof_bad = {}, {}
    for P in ids:
        sb = sorted((Q for Q in stmt_deps[P] if pos[Q] > pos[P]), key=pos.get)
        pb = sorted((Q for Q in full_deps[P] if pos[Q] > pos[P] and Q not in stmt_deps[P]),
                    key=pos.get)
        if sb:
            stmt_bad[P] = sb
        if pb:
            proof_bad[P] = pb

    # Kahn topological sort over full dependencies, doc order as tiebreak.
    placed, placedset, remaining = [], set(), list(ids)
    while remaining:
        ready = [P for P in remaining if full_deps[P] <= placedset]
        if not ready:  # cycle (granularity artifact): break by doc order
            ready = remaining
        nxt = min(ready, key=pos.get)
        placed.append(nxt)
        placedset.add(nxt)
        remaining.remove(nxt)

    return {"doc": ids, "topo": placed, "stmt_bad": stmt_bad, "proof_bad": proof_bad}


def check_order_from_edges(paper_objs, entries, stmt_edges, proof_edges=None) -> List[Finding]:
    """C12: paper statement order must respect native Lean statement edges."""
    a = analyze_order_from_edges(paper_objs, entries, stmt_edges, proof_edges)
    findings = []
    for P, qs in a["stmt_bad"].items():
        findings.append(Finding("C12", "warn",
            f"{P} is stated before {', '.join(qs)}, which its statement depends on "
            f"(introduce those first)"))
    if not a["stmt_bad"]:
        fwd = len(a["proof_bad"])
        findings.append(Finding("C12", "info",
            f"statement order is a valid linear extension of the Lean statement dependency graph"
            + (f" ({fwd} forward-declared result(s); see `span order`)" if fwd else "")))
    return findings


def run_checks(lean_nodes, paper_objs, entries, ledger_refs=False) -> List[Finding]:
    f: List[Finding] = []
    entry_by_pid = {pid: e for e in entries for pid in e.paper_ids}
    by_id = _lean_indexes(lean_nodes)

    # C1: every paper object has a unique, present id.
    seen = set()
    for o in paper_objs:
        if not o.id:
            f.append(Finding("C1", "error", "a paper object has no id", _where(o)))
            continue
        key = (getattr(o, "source", None), o.id)
        if key in seen:
            f.append(Finding("C1", "error", f"duplicate paper id '{o.id}'", _where(o)))
        seen.add(key)
    paper_id_sources = defaultdict(set)
    for o in paper_objs:
        if o.id:
            paper_id_sources[o.id].add(getattr(o, "source", None))
    for pid, sources in paper_id_sources.items():
        if len(sources) > 1:
            f.append(Finding("C15", "info",
                             f"paper id '{pid}' appears in multiple coproduct summands; ledger entries are source-qualified"))
    for nid, nodes in by_id.items():
        if len(nodes) > 1:
            srcs = ", ".join(sorted(str(n.source) for n in nodes))
            f.append(Finding("C15", "warn",
                             f"lean id '{nid}' appears in multiple coproduct summands ({srcs}); qualify refs as source:{nid}"))
    for e in entries:
        for r in getattr(e, "missing_lean_ids", []):
            f.append(Finding("C2", "error", f"{e.id}: lean ref '{r}' not in Lean spine"))
        for r in getattr(e, "ambiguous_lean_refs", []):
            f.append(Finding("C15", "error",
                             f"{e.id}: lean ref '{r}' is ambiguous across Lean coproduct summands"))

    for o in paper_objs:
        entry = entry_by_pid.get(o.id)
        valid_nodes = _entry_nodes(entry, lean_nodes) if entry else []
        check_kind = entry.kind if entry else o.kind
        # C3: kind compatibility.
        if valid_nodes and not any(kinds_compatible(check_kind, n.kind) for n in valid_nodes):
            kinds = ", ".join(sorted({n.kind for n in valid_nodes}))
            f.append(Finding("C3", "warn", f"{o.id}: kind '{check_kind}' incompatible with lean {{{kinds}}}", _where(o)))
        # C10: compatible-but-different kinds, recorded as info.
        for n in valid_nodes:
            if n.kind != check_kind and kinds_compatible(check_kind, n.kind):
                f.append(Finding("C10", "info", f"{o.id}: kind '{check_kind}' ~ lean '{n.kind}' ({n.id})", _where(o)))
        # C4: stated results should live in a labeled environment.
        if o.env and o.label:
            label_kind = _kind_from_label(o.label)
            if label_kind and label_kind != o.kind:
                f.append(Finding(
                    "C4", "warn",
                    f"{o.id}: label prefix suggests {label_kind}, but enclosing environment is {o.kind}",
                    _where(o),
                ))
        if not o.env:
            if o.kind in _STRONG_ENV_KINDS:
                f.append(Finding("C4", "warn", f"{o.id}: {o.kind} stated inline; use an amsthm environment with \\label", _where(o)))
            elif o.kind in _LIGHT_ENV_KINDS:
                f.append(Finding("C4", "info", f"{o.id}: {o.kind} stated inline (ok for in-proof objects)", _where(o)))
    # C5: duplicate / shared formalizations.
    byrefs = defaultdict(list)
    refcount = defaultdict(list)
    for e in entries:
        if not e.paper_ids or not e.lean_ids:
            continue
        refs = list(e.lean_ids)
        for pid in e.paper_ids:
            byrefs[tuple(sorted(refs))].append(pid)
            for r in refs:
                refcount[r].append(pid)
    for ids in byrefs.values():
        if len(ids) > 1:
            f.append(Finding("C5", "warn", f"objects {ids} share identical Lean refs (possible duplicate)"))
    for r, ids in refcount.items():
        if len(ids) > 1:
            f.append(Finding("C5", "info", f"lean node '{r}' referenced by {ids} (shared formalization)"))

    # C6 / C7: coverage and partial formalization.
    lean_halves = [e for e in entries if e.span_status == "lean_half"]
    if len(lean_halves) > 25:
        f.append(Finding("C6", "info",
                         f"{len(lean_halves)} Lean object(s) have no paper object (lean half-spans); use `span compare` for details"))
    for e in entries:
        if e.span_status == "lean_half" and len(lean_halves) <= 25:
            src = f" in {e.lean_sources[0]}" if e.lean_sources else ""
            f.append(Finding("C6", "info", f"{e.lean_ids[0]} has no paper object (lean half-span){src}"))
        if e.span_status == "coherent" and not e.fully_formalized:
            f.append(Finding("C7", "warn", f"{e.id}: coherent but not fully formalized (stated, not proved)"))

    return f


# --- C8: optional LaTeX compile check --------------------------------------


def check_latex_compiles(paper_path) -> List[Finding]:
    try:
        subprocess.run(["pdflatex", "--version"], stdout=subprocess.DEVNULL,
                       stderr=subprocess.DEVNULL, timeout=15)
    except Exception:
        return [Finding("C8", "info", "pdflatex not found; LaTeX compile check skipped")]
    srcdir = os.path.dirname(os.path.abspath(paper_path))
    name = os.path.basename(paper_path)
    try:
        subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", name],
            cwd=srcdir, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=180,
        )
    except Exception:
        return [Finding("C8", "error", "LaTeX compile failed")]
    log = os.path.join(srcdir, os.path.splitext(name)[0] + ".log")
    if not os.path.exists(log):
        return [Finding("C8", "error", "LaTeX compile failed")]
    m = re.search(r"Output written on .*?\((\d+) page", open(log, errors="ignore").read())
    pages = int(m.group(1)) if m else None
    if pages is None:
        return [Finding("C8", "error", "LaTeX compile failed")]
    return [Finding("C8", "info", f"LaTeX compiles to {pages} page(s)")]
