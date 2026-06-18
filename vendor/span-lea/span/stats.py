"""Summary statistics over the paper, the Lean spine, and the alignment."""
from __future__ import annotations

import os
import re
from collections import Counter

from .reconcile import summarize


def compute_stats(lean_nodes, paper_objs, entries, paper_path=None, lean_dir=None,
                  lean_input_path=None) -> dict:
    decls = [d for n in lean_nodes for d in n.decls]
    proof_nodes = [n for n in lean_nodes if n.status.proof_ok is not None]
    proof_ok = sum(1 for n in proof_nodes if n.status.proof_ok)
    summ = summarize(entries)
    npaper = len(paper_objs)
    # The fiber of F over a paper object = the Lean decls realizing it; its size
    # is the fan-out (1 paper object -> many Lean nodes).
    fiber = sorted(
        ((len(e.lean_ids), e.id) for e in entries if e.span_status == "coherent"),
        reverse=True,
    )

    stats = {
        "paper": {
            "objects": npaper,
            "by_kind": dict(Counter(o.kind for o in paper_objs)),
            "in_environment": sum(1 for o in paper_objs if o.env),
        },
        "lean": {
            "nodes": len([n for n in lean_nodes if n.id]),
            "by_kind": dict(Counter(n.kind for n in lean_nodes if n.id)),
            "decls": len(decls),
            "unique_decls": len(set(decls)),
            "statement_formalized": sum(1 for n in lean_nodes if n.status.statement_ok),
            "proof_formalized": f"{proof_ok}/{len(proof_nodes)}",
        },
        "alignment": {
            **summ,
            "coverage_pct": round(100 * summ["coherent"] / npaper, 1) if npaper else 0.0,
            "largest_fiber": fiber[:3],
        },
    }

    paper_paths = paper_path if isinstance(paper_path, (list, tuple)) else [paper_path]
    paper_paths = [p for p in paper_paths if p and os.path.exists(p)]
    lean_input_paths = (
        lean_input_path if isinstance(lean_input_path, (list, tuple)) else [lean_input_path]
    )
    lean_input_paths = [p for p in lean_input_paths if p]
    lean_sources = {getattr(n, "source", None) for n in lean_nodes if getattr(n, "source", None)}
    paper_summands = len(paper_paths) if paper_paths else 1
    lean_summands = len(lean_input_paths) if lean_input_paths else (len(lean_sources) if lean_sources else 1)
    corpus = paper_summands > 1 or lean_summands > 1

    if paper_paths:
        if corpus:
            stats["paper"]["summands"] = paper_summands
        texts = [open(p, errors="ignore").read() for p in paper_paths]
        stats["paper"]["source_files"] = len(paper_paths)
        stats["paper"]["lines"] = sum(t.count("\n") + 1 for t in texts)
        stats["paper"]["labels"] = sum(len(re.findall(r"\\label\{", t)) for t in texts)
        stats["paper"]["citations"] = sum(len(re.findall(r"\\bibitem", t)) for t in texts)

    if corpus:
        stats["lean"]["summands"] = lean_summands

    if corpus:
        stats["alignment"]["shape"] = "coproduct span"
        stats["alignment"]["paper_corpus"] = (
            f"coproduct of {paper_summands} paper summands"
        )
        stats["alignment"]["lean_corpus"] = (
            f"coproduct of {lean_summands} Lean summands"
        )

    if lean_dir and os.path.isdir(lean_dir):
        files = []
        for root, _dirs, fs in os.walk(lean_dir):
            if ".lake" in root.split(os.sep):
                continue
            files += [os.path.join(root, fn) for fn in fs if fn.endswith(".lean")]
        stats["lean"]["source_files"] = len(files)
        stats["lean"]["source_lines"] = sum(
            sum(1 for _ in open(p, errors="ignore")) for p in files
        )
    return stats
