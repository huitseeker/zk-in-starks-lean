"""span: align a math paper (LaTeX) with its Lean formalization.

Usable as a CLI (``span ...``) and as a library:

    import span
    lean  = span.parse_lean_sources(["lean"])
    paper = span.parse_paper("latex/main.tex")
    entries = span.reconcile(lean, paper)
    findings = span.run_checks(lean, paper, entries)
"""
from .checks import (analyze_order_from_edges, check_latex_compiles,
                     check_order_from_edges, run_checks)
from .graphviz import to_dot, to_dot_paper
from .lean_decls import check_lean_decls, index_lean_decls
from .lean_deps import (derive_lean_edges_from_lean_nodes,
                        derive_paper_edges_from_lean,
                        derive_paper_edges_from_lean_with_provenance,
                        extract_lean_deps, transitive_reduce_edges)
from .lean_parser import parse_lean_source, parse_lean_sources
from .model import (KIND_COMPAT, STATEMENT_KINDS, Finding, LeanNode, LedgerEntry,
                    PaperObject, Status, kinds_compatible)
from .paper_graph import (derive_latex_ref_edge_provenance,
                          derive_latex_ref_edges, derive_native_paper_graph_edges,
                          derive_native_paper_graph_edges_with_provenance,
                          derive_native_paper_graph_order,
                          derive_native_paper_order_edges)
from .paper_parser import parse_paper, parse_papers
from .reconcile import build_ledger_dict, reconcile, reconcile_with_ledger, summarize
from .stats import compute_stats
from .vocabulary import (CHECK_FAMILY, FAMILY_LABEL, SPAN_SHAPE,
                         check_family, equivalent_verdict, family_label,
                         span_shape)

__version__ = "0.2.0"

__all__ = [
    "LeanNode", "PaperObject", "LedgerEntry", "Status", "Finding",
    "KIND_COMPAT", "STATEMENT_KINDS", "kinds_compatible",
    "parse_lean_source", "parse_lean_sources", "parse_paper", "parse_papers",
    "reconcile", "reconcile_with_ledger", "summarize",
    "build_ledger_dict", "run_checks", "check_latex_compiles",
    "analyze_order_from_edges", "check_order_from_edges", "compute_stats",
    "check_lean_decls", "index_lean_decls",
    "derive_lean_edges_from_lean_nodes",
    "derive_paper_edges_from_lean",
    "derive_paper_edges_from_lean_with_provenance", "extract_lean_deps",
    "transitive_reduce_edges", "derive_latex_ref_edge_provenance",
    "derive_latex_ref_edges", "derive_native_paper_graph_edges",
    "derive_native_paper_graph_edges_with_provenance", "derive_native_paper_graph_order",
    "derive_native_paper_order_edges",
    "CHECK_FAMILY", "FAMILY_LABEL", "SPAN_SHAPE", "check_family",
    "family_label", "span_shape", "equivalent_verdict",
    "to_dot", "to_dot_paper", "__version__",
]
