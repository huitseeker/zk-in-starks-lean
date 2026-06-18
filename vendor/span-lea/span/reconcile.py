"""Reconcile the paper and Lean spines into ledger entries (the .lea content)."""
from __future__ import annotations

from collections import Counter
import os
from typing import Dict, List, Optional

from .model import (KIND_COMPAT_DOC, LeanNode, LedgerEntry, PaperObject,
                    kinds_compatible)


def _slug(pid: str) -> str:
    return "align:" + (pid.split(":", 1)[1] if ":" in pid else pid)


def _source_aliases(source: Optional[str]) -> set:
    if not source:
        return set()
    base = os.path.basename(source)
    stem = os.path.splitext(base)[0]
    return {source, base, stem}


def _entry_id(o: PaperObject, duplicate_paper_ids: bool) -> str:
    if not duplicate_paper_ids or not o.source:
        return _slug(o.id)
    src = rekey_source(o.source)
    return f"align:{src}:{o.id}"


def rekey_source(source: str) -> str:
    return source.replace("\\", "/").replace("/", "::").replace(":", "_")


def _agg_status(nodes: List[LeanNode]):
    if not nodes:
        return "none", False
    ff = all(n.status.fully_ok() for n in nodes)
    if any(n.status.proof_ok for n in nodes):
        return "proved", ff
    if all(n.status.statement_ok for n in nodes):
        return "defined", ff
    return "none", ff


def reconcile(
    lean_nodes: List[LeanNode],
    paper_objs: List[PaperObject],
    notes: Optional[Dict[str, str]] = None,
    include_uncovered_lean: bool = True,
    ref_overrides: Optional[Dict[str, List[str]]] = None,
) -> List[LedgerEntry]:
    notes = notes or {}
    ref_overrides = ref_overrides or {}
    by_id: Dict[str, List[LeanNode]] = {}
    by_qualified: Dict[str, LeanNode] = {}
    by_decl: Dict[str, List[LeanNode]] = {}
    for n in lean_nodes:
        if not n.id:
            continue
        by_id.setdefault(n.id, []).append(n)
        for alias in _source_aliases(n.source):
            by_qualified[f"{alias}:{n.id}"] = n
        for d in n.decls:
            by_decl.setdefault(d, []).append(n)
    duplicate_paper_ids = any(c > 1 for c in Counter(o.id for o in paper_objs if o.id).values())
    entries: List[LedgerEntry] = []
    referenced = set()

    def resolve_ref(ref: str):
        if ref in by_qualified:
            return by_qualified[ref], None, None
        if ref in by_decl:
            nodes = by_decl[ref]
            if len(nodes) == 1:
                return nodes[0], None, None
            return None, None, ref
        nodes = by_id.get(ref, [])
        if len(nodes) == 1:
            return nodes[0], None, None
        if len(nodes) > 1:
            return None, None, ref
        return None, ref, None

    for o in paper_objs:
        refs = list(ref_overrides.get(o.id, []))
        if o.id not in ref_overrides and o.id:
            node, miss, amb = resolve_ref(o.id)
            if node is not None or amb is not None:
                refs = [o.id]
        missing: List[str] = []
        ambiguous: List[str] = []
        valid_nodes: List[LeanNode] = []
        for r in refs:
            node, miss, amb = resolve_ref(r)
            if node is not None:
                valid_nodes.append(node)
                referenced.add((node.source, node.id))
            elif amb is not None:
                ambiguous.append(amb)
            else:
                missing.append(miss)
        valid = [n.id for n in valid_nodes]
        if not refs:
            ss = "paper_half"
        elif missing or ambiguous:
            ss = "incoherent"
        elif any(kinds_compatible(o.kind, n.kind) for n in valid_nodes):
            ss = "coherent"
        else:
            ss = "incoherent"
        decls: List[str] = []
        for n in valid_nodes:
            decls += n.decls
        status, ff = _agg_status(valid_nodes)
        title = o.title or (valid_nodes[0].title if valid_nodes else None) or o.id
        eid = _entry_id(o, duplicate_paper_ids)
        entries.append(
            LedgerEntry(
                id=eid,
                kind=o.kind,
                title=title,
                paper_ids=[o.id],
                lean_ids=valid,
                lean_decls=decls,
                paper_location=o.location(),
                status=status,
                fully_formalized=ff,
                span_status=ss,
                note=notes.get(eid) or notes.get(_slug(o.id)),
                statement=None,
                missing_lean_ids=missing,
                ambiguous_lean_refs=ambiguous,
                paper_sources=[o.source] if o.source else [],
                lean_sources=sorted({n.source for n in valid_nodes if n.source}),
            )
        )

    if include_uncovered_lean:
        for n in lean_nodes:
            if not n.id or (n.source, n.id) in referenced:
                continue
            status = (
                "proved" if n.status.proof_ok
                else ("defined" if n.status.statement_ok else "none")
            )
            entries.append(
                LedgerEntry(
                    id=_slug(n.id),
                    kind=n.kind,
                    title=n.title,
                    paper_ids=[],
                    lean_ids=[n.id],
                    lean_decls=list(n.decls),
                    paper_location=None,
                    status=status,
                    fully_formalized=n.status.fully_ok(),
                    span_status="lean_half",
                    note=notes.get(_slug(n.id)),
                    lean_sources=[n.source] if n.source else [],
                )
            )
    return entries


def reconcile_with_ledger(
    lean_nodes: List[LeanNode],
    paper_objs: List[PaperObject],
    ledger: dict,
    notes: Optional[Dict[str, str]] = None,
    include_uncovered_lean: bool = False,
) -> List[LedgerEntry]:
    """Validate/rebuild entries from a durable .lea alignment ledger.

    The ledger is the curated bridge: it names paper ids and Lean declaration
    names directly.  We pass those references to normal reconciliation as an
    explicit override map, keeping paper objects independent of Lean refs.
    """
    by_paper = {o.id: o for o in paper_objs if o.id}
    by_id: Dict[str, List[LeanNode]] = {}
    by_decl: Dict[str, List[LeanNode]] = {}
    for n in lean_nodes:
        if not n.id:
            continue
        by_id.setdefault(n.id, []).append(n)
        for d in n.decls:
            by_decl.setdefault(d, []).append(n)

    def resolve_nodes(refs: List[str]) -> List[LeanNode]:
        out: List[LeanNode] = []
        seen = set()
        for ref in refs:
            nodes = by_decl.get(ref) or by_id.get(ref) or []
            if len(nodes) == 1:
                key = (nodes[0].source, nodes[0].id)
                if key not in seen:
                    out.append(nodes[0])
                    seen.add(key)
        return out

    synthetic: List[PaperObject] = []
    ref_overrides: Dict[str, List[str]] = {}
    curated_lean_halves = []
    used_paper = set()
    raw_by_paper = {}
    for raw in ledger.get("entries", []):
        paper_ids = list(raw.get("paper_ids", []))
        refs = list(raw.get("lean_decls", [])) or list(raw.get("lean_ids", []))
        if paper_ids:
            for pid in paper_ids:
                base = by_paper.get(pid)
                if base is None:
                    continue
                synthetic.append(PaperObject(
                    id=base.id,
                    kind=raw.get("kind") or base.kind,
                    line=base.line,
                    section=base.section,
                    env=base.env,
                    label=base.label,
                    title=raw.get("title") or base.title,
                    statement=base.statement,
                    source=base.source,
                ))
                ref_overrides[pid] = refs
                used_paper.add(pid)
                raw_by_paper[pid] = raw
        elif refs:
            if raw.get("span_status") == "lean_half" and not (
                raw.get("curated") or raw.get("note") or not str(raw.get("id", "")).startswith("align:")
            ):
                continue
            curated_lean_halves.append((raw, refs))

    for o in paper_objs:
        if o.id not in used_paper:
            synthetic.append(o)

    entries = reconcile(lean_nodes, synthetic, notes=notes,
                        include_uncovered_lean=include_uncovered_lean,
                        ref_overrides=ref_overrides)
    grouped = set()
    additions: List[LedgerEntry] = []
    for raw, refs in curated_lean_halves:
        nodes = resolve_nodes(refs)
        if not nodes:
            continue
        for n in nodes:
            grouped.add((n.source, n.id))
        status, ff = _agg_status(nodes)
        decls: List[str] = []
        for n in nodes:
            decls += n.decls
        additions.append(LedgerEntry(
            id=raw.get("id") or _slug(nodes[0].id),
            kind=raw.get("kind") or nodes[0].kind,
            title=raw.get("title") or nodes[0].title,
            paper_ids=[],
            lean_ids=[n.id for n in nodes],
            lean_decls=decls,
            paper_location=None,
            status=status,
            fully_formalized=ff,
            span_status="lean_half",
            note=raw.get("note"),
            statement=raw.get("statement"),
            lean_sources=sorted({n.source for n in nodes if n.source}),
        ))
    if grouped:
        entries = [
            e for e in entries
            if not (
                e.span_status == "lean_half"
                and len(e.lean_ids) == 1
                and ((e.lean_sources[0] if e.lean_sources else None), e.lean_ids[0]) in grouped
            )
        ]
        entries.extend(additions)
    raw_by_id = {e.get("id"): e for e in ledger.get("entries", [])}
    for e in entries:
        raw = raw_by_paper.get(e.paper_ids[0]) if e.paper_ids else raw_by_id.get(e.id)
        if raw:
            e.id = raw.get("id") or e.id
            e.note = e.note or raw.get("note")
            e.title = raw.get("title") or e.title
            e.statement = e.statement or raw.get("statement")
    return entries


def summarize(entries: List[LedgerEntry]) -> dict:
    c = Counter(e.span_status for e in entries)
    return {
        "entries": len(entries),
        "coherent": c["coherent"],
        "paper_half": c["paper_half"],
        "lean_half": c["lean_half"],
        "incoherent": c["incoherent"],
        "fully_formalized_matches": sum(
            1 for e in entries if e.span_status == "coherent" and e.fully_formalized
        ),
    }


def build_ledger_dict(lean_nodes, paper_objs, entries, paper_name, lean_name) -> dict:
    papers = list(paper_name) if isinstance(paper_name, (list, tuple)) else [paper_name]
    leans = list(lean_name) if isinstance(lean_name, (list, tuple)) else [lean_name]
    summary = {
        "paper_objects": len(paper_objs),
        "lean_nodes": len([n for n in lean_nodes if n.id]),
    }
    corpus = len(papers) > 1 or len(leans) > 1
    if corpus:
        summary.update({
            "paper_summands": len(papers),
            "lean_summands": len(leans),
            "alignment_shape": "coproduct span",
        })
    summary.update(summarize(entries))
    d = {
        "schema": "span/2" if corpus else "span/1",
        "generated_by": "span",
        "summary": summary,
        "kind_compat": KIND_COMPAT_DOC,
        "entries": [e.to_dict() for e in entries],
    }
    if corpus:
        d["papers"] = papers
        d["leans"] = leans
    if len(papers) == 1:
        d["paper"] = papers[0]
    if len(leans) == 1:
        d["lean"] = leans[0]
    return d
