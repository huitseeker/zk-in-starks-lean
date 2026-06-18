"""Derive paper-facing graph edges from the native paper/Lean/span data.

The graph nodes are ledger owners: a paper label for ordinary entries and the
ledger id for curated Lean half-spans.  Edges come from two deterministic
sources:

* Lean elaborator dependencies between ledger-owned declarations, projected
  through the ledger.  These are formal/statement edges.
* LaTeX cross-references in proof contexts and in simple "follows by" summary
  sentences.  These are proof-use edges.

No LLM or external edge annotations are involved.
"""
from __future__ import annotations

import re
from bisect import bisect_left
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

from .lean_deps import (derive_paper_edges_from_lean,
                        derive_paper_edges_from_lean_with_provenance,
                        transitive_reduce_edges)
from .model import Finding

Edge = Tuple[str, str]

RESULT_KINDS = {"lemma", "theorem", "proposition", "corollary", "claim", "conjecture"}

LABEL_RE = re.compile(r"\\label\{([^}]*)\}")
PROOF_RE = re.compile(
    r"\\begin\{proof\}(?:\[((?:[^\[\]]|\[[^\]]*\])*)\])?(.*?)\\end\{proof\}",
    re.DOTALL,
)
REF_RE = re.compile(
    r"\\(?:ref|eqref|autoref|cref|Cref|vref|Vref|pageref|nameref)\*?\{([^}]*)\}"
)
FOLLOWS_RE = re.compile(r"\bfollows?\b|\bfollowing from\b", re.IGNORECASE)


def _owner(e) -> Optional[str]:
    if e.paper_ids:
        return e.paper_ids[0]
    if e.span_status == "lean_half":
        return e.id
    return None


def _entry_by_owner(entries) -> Dict[str, object]:
    out = {}
    for e in entries or []:
        owner = _owner(e)
        if owner:
            out[owner] = e
    return out


def paper_graph_owners(paper_objs, entries) -> List[str]:
    """Return the display owners for a paper-facing graph.

    Owners are ordinary paper labels in LaTeX order, followed by curated
    Lean-half ledger ids.  This mirrors the node universe used by
    ``to_dot_paper`` when native projected edges are supplied.
    """
    entry_by_owner = _entry_by_owner(entries)
    owner_set = set(entry_by_owner)
    paper_order = [o.id for o in paper_objs or [] if o.id in owner_set]
    seen = set(paper_order)
    paper_order.extend(sorted(
        owner for owner in owner_set - seen
        if not str(owner).startswith("lean::")
    ))
    paper_order.extend(sorted(
        owner for owner in owner_set
        if str(owner).startswith("lean::")
    ))
    return paper_order


def derive_native_paper_graph_order(paper_objs, entries,
                                    stmt_edges: Set[Edge],
                                    proof_edges: Set[Edge]) -> List[str]:
    """Topologically order displayed owners, using LaTeX order as tie-breaker.

    Edges point from prerequisite to dependent.  The returned order is therefore
    bottom-to-top: prerequisites appear before the objects that use them.  Paper
    labels keep their LaTeX reading order whenever the dependency relation leaves
    a tie; Lean-half nodes are placed near their neighboring paper objects by a
    deterministic neighbor-position anchor.
    """
    owners = paper_graph_owners(paper_objs, entries)
    owner_set = set(owners)
    paper_pos = {o.id: i for i, o in enumerate(paper_objs or [])}
    edges = {
        (q, p) for q, p in set(stmt_edges) | set(proof_edges)
        if q in owner_set and p in owner_set and q != p
    }

    by_src: Dict[str, Set[str]] = {owner: set() for owner in owners}
    indeg: Dict[str, int] = {owner: 0 for owner in owners}
    undirected: Dict[str, Set[str]] = {owner: set() for owner in owners}
    for q, p in edges:
        if p not in by_src[q]:
            by_src[q].add(p)
            indeg[p] += 1
        undirected[q].add(p)
        undirected[p].add(q)

    def anchor(owner: str):
        if owner in paper_pos:
            return (float(paper_pos[owner]), 0, owner)
        nbr_positions = [paper_pos[n] for n in undirected.get(owner, set()) if n in paper_pos]
        if nbr_positions:
            return (sum(nbr_positions) / len(nbr_positions), 1, owner)
        return (float(len(paper_pos)), 2, owner)

    ready = sorted([owner for owner in owners if indeg[owner] == 0], key=anchor)
    out: List[str] = []
    while ready:
        owner = ready.pop(0)
        out.append(owner)
        for dep in sorted(by_src[owner], key=anchor):
            indeg[dep] -= 1
            if indeg[dep] == 0:
                ready.append(dep)
        ready.sort(key=anchor)

    if len(out) != len(owners):
        # Keep output deterministic if an unexpected cycle gets through; the
        # graph renderer will still show the real edges.
        out_set = set(out)
        out.extend(sorted((owner for owner in owners if owner not in out_set), key=anchor))
    return out


def _refs(text: str, labels: Set[str]) -> List[str]:
    return [lab for lab, _pos in _refs_with_pos(text, labels)]


def _refs_with_pos(text: str, labels: Set[str], offset: int = 0) -> List[Tuple[str, int]]:
    refs: List[Tuple[str, int]] = []
    seen = set()
    for m in REF_RE.finditer(text or ""):
        for lab in m.group(1).split(","):
            lab = lab.strip()
            if lab in labels and lab not in seen:
                refs.append((lab, offset + m.start()))
                seen.add(lab)
    return refs


def _line_at(text: str, pos: int) -> int:
    return text.count("\n", 0, pos) + 1


def _compact(text: str, limit: int = 220) -> str:
    text = re.sub(r"\s+", " ", text or "").strip()
    if len(text) <= limit:
        return text
    return text[:limit - 3].rstrip() + "..."


def _label_positions(text: str, labels: Set[str]) -> List[Tuple[int, str]]:
    return [(m.start(), m.group(1).strip()) for m in LABEL_RE.finditer(text)
            if m.group(1).strip() in labels]


def _previous_result_label(positions: Sequence[Tuple[int, str]], pos: int,
                           result_labels: Set[str]) -> Optional[str]:
    starts = [p for p, _ in positions]
    i = bisect_left(starts, pos) - 1
    while i >= 0:
        lab = positions[i][1]
        if lab in result_labels:
            return lab
        i -= 1
    return None


def _enclosing_proof_context(contexts: Sequence[Tuple[int, int, str]],
                             pos: int) -> Optional[Tuple[int, str]]:
    for start, end, target in contexts:
        if start < pos < end:
            return start, target
    return None


def _sentences(text: str) -> Iterable[str]:
    """Yield rough prose sentences.  This is only for explicit ref patterns."""
    for _start, sent in _sentences_with_pos(text):
        yield sent


def _sentences_with_pos(text: str) -> Iterable[Tuple[int, str]]:
    """Yield rough prose sentences with their start offsets."""
    start = 0
    for m in re.finditer(r"(?<=[.!?])\s+", text):
        sent = text[start:m.start()].strip()
        if sent:
            yield start, sent
        start = m.end()
    tail = text[start:].strip()
    if tail:
        yield start, tail


def derive_latex_ref_edge_provenance(papers, paper_objs, entries) -> Dict[Edge, List[dict]]:
    """Derive proof-use edges from explicit LaTeX references.

    A reference edge ``Q -> P`` is emitted when the source text gives a direct
    human proof use of object ``Q`` for object ``P``.  The extractor deliberately
    uses local syntactic contexts only:

    * references inside ``proof`` environments point to the proved object;
    * references immediately preceding inline result labels point to that label;
    * inline result labels inside a proof point to the object being proved;
    * in a sentence like ``Theorem P follows by combining Q and R``, the first
      reference is treated as the target and later references as prerequisites.
    """
    entry_by_owner = _entry_by_owner(entries)
    owner_labels = {owner for owner in entry_by_owner if not owner.startswith("lean::")}
    if not owner_labels:
        return {}

    paper_by_id = {o.id: o for o in paper_objs or []}
    result_labels = {
        lab for lab in owner_labels
        if getattr(entry_by_owner.get(lab), "kind", paper_by_id.get(lab).kind if paper_by_id.get(lab) else None)
        in RESULT_KINDS
    }
    provenance: Dict[Edge, List[dict]] = {}

    def add(edge: Edge, record: dict):
        provenance.setdefault(edge, []).append(record)

    for paper in papers or []:
        text = open(paper, encoding="utf-8").read()
        positions = _label_positions(text, owner_labels)
        proof_matches = list(PROOF_RE.finditer(text))
        proof_contexts: List[Tuple[int, int, str]] = []

        # Proof environments: target is the proof title's ref, or otherwise the
        # most recent result label before the proof.
        for m in proof_matches:
            title, body = m.group(1) or "", m.group(2) or ""
            title_refs = _refs(title, owner_labels)
            target = next((r for r in title_refs if r in result_labels), None)
            if target is None:
                target = _previous_result_label(positions, m.start(), result_labels)
            if target is None:
                continue
            proof_contexts.append((m.start(), m.end(), target))
            ref_positions = []
            if m.group(1) is not None:
                ref_positions.extend(_refs_with_pos(title, owner_labels, m.start(1)))
            ref_positions.extend(_refs_with_pos(body, owner_labels, m.start(2)))
            for dep, ref_pos in ref_positions:
                if dep != target:
                    add((dep, target), {
                        "source": "latex",
                        "rule": "proof_ref",
                        "paper": paper,
                        "line": _line_at(text, ref_pos),
                        "ref_label": dep,
                        "proof_target": target,
                    })

        # Inline result labels inside prose proofs, such as a labeled recurrence
        # or loss estimate.  Environment statements are handled by their proofs.
        for i, (pos, target) in enumerate(positions):
            pobj = paper_by_id.get(target)
            if target not in result_labels or getattr(pobj, "env", None):
                continue
            proof_context = _enclosing_proof_context(proof_contexts, pos)
            if proof_context is None:
                continue
            proof_start, proof_target = proof_context
            if proof_target != target:
                add((target, proof_target), {
                    "source": "latex",
                    "rule": "inline_subclaim",
                    "paper": paper,
                    "line": _line_at(text, pos),
                    "inline_label": target,
                    "proof_target": proof_target,
                })
            prev = max(positions[i - 1][0] if i else 0, proof_start)
            segment = text[prev:pos]
            for dep, ref_pos in _refs_with_pos(segment, owner_labels, prev):
                if dep != target:
                    add((dep, target), {
                        "source": "latex",
                        "rule": "inline_ref_to_result",
                        "paper": paper,
                        "line": _line_at(text, ref_pos),
                        "ref_label": dep,
                        "inline_label": target,
                    })

        # Summary sentences where an earlier theorem is explicitly derived from
        # named results, outside a formal proof environment.
        prose_text = PROOF_RE.sub(lambda m: " " * (m.end() - m.start()), text)
        for sent_pos, sent in _sentences_with_pos(prose_text):
            if not FOLLOWS_RE.search(sent):
                continue
            refs = _refs_with_pos(sent, owner_labels, sent_pos)
            if len(refs) < 2 or refs[0][0] not in result_labels:
                continue
            target = refs[0][0]
            for dep, ref_pos in refs[1:]:
                if dep != target:
                    add((dep, target), {
                        "source": "latex",
                        "rule": "summary_follows",
                        "paper": paper,
                        "line": _line_at(text, ref_pos),
                        "ref_label": dep,
                        "target": target,
                        "sentence": _compact(sent),
                    })

    return provenance


def derive_latex_ref_edges(papers, paper_objs, entries) -> Set[Edge]:
    return set(derive_latex_ref_edge_provenance(papers, paper_objs, entries))


def _display_policy(display_policy: Optional[dict] = None) -> dict:
    policy = display_policy or {}
    return {
        "suppress_formal_edges_from_sections": set(
            policy.get("suppress_formal_edges_from_sections") or []
        ),
        "suppress_formal_edges_into_inline_definition_anchors": policy.get(
            "suppress_formal_edges_into_inline_definition_anchors", True,
        ),
    }


def _suppress_formal_edge(edge: Edge, entry_by_owner, paper_by_id,
                          display_policy: Optional[dict] = None) -> Optional[str]:
    q, p = edge
    q_obj = paper_by_id.get(q)
    p_obj = paper_by_id.get(p)
    p_entry = entry_by_owner.get(p)
    policy = _display_policy(display_policy)

    # Some projects put certification/wrapper objects in a section whose formal
    # dependencies would be visual noise in a paper-facing figure.  Such
    # project-specific suppression must be requested by the ledger; span does
    # not hard-code section names.
    if (q_obj and p_obj and q_obj.section in policy["suppress_formal_edges_from_sections"]
            and p_obj.section != q_obj.section):
        return f"formal edge from configured display-suppressed section {q_obj.section!r}"

    # Inline prose labels for definitions are anchors, not separate displayed
    # definition environments; their low-level type dependencies are too noisy
    # for the paper-facing graph.
    if (policy["suppress_formal_edges_into_inline_definition_anchors"]
            and p_entry and getattr(p_entry, "kind", None) == "definition"
            and p_obj is not None and p_obj.env is None):
        return "formal edge into inline definition anchor"

    return None


def _filter_formal_edges_with_reasons(
        edges: Set[Edge], entries, paper_objs, display_policy: Optional[dict] = None
) -> Tuple[Set[Edge], Dict[Edge, str], Dict[str, int]]:
    entry_by_owner = _entry_by_owner(entries)
    paper_by_id = {o.id: o for o in paper_objs or []}
    kept: Set[Edge] = set()
    reasons: Dict[Edge, str] = {}
    counts: Dict[str, int] = {}
    for edge in edges:
        reason = _suppress_formal_edge(edge, entry_by_owner, paper_by_id,
                                       display_policy=display_policy)
        if reason:
            reasons[edge] = reason
            counts[reason] = counts.get(reason, 0) + 1
        else:
            kept.add(edge)
    return kept, reasons, counts


def _filter_formal_edges(edges: Set[Edge], entries, paper_objs,
                         display_policy: Optional[dict] = None) -> Tuple[Set[Edge], Dict[str, int]]:
    kept, _reasons, counts = _filter_formal_edges_with_reasons(
        edges, entries, paper_objs, display_policy=display_policy,
    )
    return kept, counts


def _provenance_records(*maps: Dict[Edge, List[dict]], edge: Edge) -> List[dict]:
    records: List[dict] = []
    for provenance in maps:
        records.extend(provenance.get(edge, []))
    return sorted(records, key=lambda r: (
        str(r.get("source", "")),
        str(r.get("rule", "")),
        str(r.get("paper", "")),
        int(r.get("line", 0) or 0),
        str(r.get("dependency_decl", "")),
        str(r.get("dependent_decl", "")),
        str(r.get("ref_label", "")),
    ))


def _edge_audit(formal_raw: Set[Edge], formal: Set[Edge],
                formal_provenance: Dict[Edge, List[dict]],
                latex_edges: Set[Edge],
                latex_provenance: Dict[Edge, List[dict]],
                suppressed: Dict[Edge, str],
                displayed: Set[Edge],
                stmt_edges: Set[Edge],
                proof_edges: Set[Edge],
                paper_objs) -> List[dict]:
    paper_pos = {o.id: i for i, o in enumerate(paper_objs or [])}
    combined = formal | latex_edges
    all_edges = sorted(formal_raw | latex_edges | displayed | set(suppressed))
    audit = []
    for q, p in all_edges:
        if (q, p) in displayed:
            status = "displayed"
        elif (q, p) in combined:
            status = "transitively_reduced"
        else:
            status = "suppressed"

        display_kind = None
        if (q, p) in stmt_edges:
            display_kind = "statement"
        elif (q, p) in proof_edges:
            display_kind = "proof"

        raw_kinds = []
        if (q, p) in formal_raw:
            raw_kinds.append("statement")
        if (q, p) in latex_edges:
            raw_kinds.append("proof")

        record = {
            "from": q,
            "to": p,
            "status": status,
            "displayed": (q, p) in displayed,
            "display_kind": display_kind,
            "raw_kinds": raw_kinds,
            "forward_in_paper": (
                (q, p) in latex_edges
                and q in paper_pos
                and p in paper_pos
                and paper_pos[p] < paper_pos[q]
            ),
            "provenance": _provenance_records(
                formal_provenance, latex_provenance, edge=(q, p),
            ),
        }
        if (q, p) in suppressed:
            record["suppressed_formal_reason"] = suppressed[(q, p)]
        audit.append(record)
    return audit


def derive_native_paper_graph_edges_with_provenance(
        papers, paper_objs, entries, lean_dir, module: Optional[str] = None,
        timeout: int = 600, reduce_edges: bool = True,
        display_policy: Optional[dict] = None,
) -> Tuple[Set[Edge], Set[Edge], List[Finding], List[dict]]:
    """Return ``(statement_edges, proof_edges, findings)`` for the paper figure.

    The combined edge set is transitively reduced for display.  A reduced edge is
    solid iff it survived the Lean formal-dependency filter; otherwise it is a
    dashed LaTeX proof-use edge.
    """
    formal_raw, findings, formal_provenance = derive_paper_edges_from_lean_with_provenance(
        entries, lean_dir, module=module, timeout=timeout,
    )
    if any(f.severity == "error" for f in findings):
        return set(), set(), findings, []

    formal, suppressed_edges, suppressed = _filter_formal_edges_with_reasons(
        formal_raw, entries, paper_objs, display_policy=display_policy,
    )
    latex_provenance = derive_latex_ref_edge_provenance(papers, paper_objs, entries)
    latex_edges = set(latex_provenance)
    combined = formal | latex_edges
    displayed = transitive_reduce_edges(combined) if reduce_edges else combined

    stmt_edges = {e for e in displayed if e in formal}
    proof_edges = displayed - stmt_edges
    audit = _edge_audit(
        formal_raw, formal, formal_provenance,
        latex_edges, latex_provenance,
        suppressed_edges, displayed, stmt_edges, proof_edges, paper_objs,
    )

    if suppressed:
        detail = "; ".join(f"{reason}: {n}" for reason, n in sorted(suppressed.items()))
        findings.append(Finding("G1", "info", f"suppressed {sum(suppressed.values())} formal display edge(s): {detail}"))
    findings.append(Finding(
        "G1", "info",
        f"native paper graph: {len(formal_raw)} raw Lean edge(s), "
        f"{len(formal)} formal edge(s) after display policy, "
        f"{len(latex_edges)} LaTeX proof-reference edge(s), "
        f"{len(stmt_edges) + len(proof_edges)} displayed edge(s)"
        + (" after transitive reduction" if reduce_edges else " without reduction"),
    ))
    return stmt_edges, proof_edges, findings, audit


def derive_native_paper_order_edges(
        papers, paper_objs, entries, lean_dir, module: Optional[str] = None,
        timeout: int = 600,
) -> Tuple[Set[Edge], Set[Edge], List[Finding]]:
    """Return raw statement/proof edges for paper-order checking.

    Statement edges are raw Lean formal dependencies projected through the
    ledger.  They are intentionally not display-suppressed or transitively
    reduced: display policy may simplify a figure, but it must not weaken the
    statement-order check.  Proof edges are explicit LaTeX proof references.
    """
    formal_raw, findings, _formal_provenance = derive_paper_edges_from_lean_with_provenance(
        entries, lean_dir, module=module, timeout=timeout,
    )
    if any(f.severity == "error" for f in findings):
        return set(), set(), findings
    proof_edges = derive_latex_ref_edges(papers, paper_objs, entries)
    return formal_raw, proof_edges, findings


def derive_native_paper_graph_edges(papers, paper_objs, entries, lean_dir,
                                    module: Optional[str] = None,
                                    timeout: int = 600,
                                    reduce_edges: bool = True,
                                    display_policy: Optional[dict] = None) -> Tuple[Set[Edge], Set[Edge], List[Finding]]:
    stmt_edges, proof_edges, findings, _audit = derive_native_paper_graph_edges_with_provenance(
        papers, paper_objs, entries, lean_dir, module=module,
        timeout=timeout, reduce_edges=reduce_edges,
        display_policy=display_policy,
    )
    return stmt_edges, proof_edges, findings
