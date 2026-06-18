"""The structural vocabulary of span.

Each ledger entry is a span with a paper leg and a Lean leg. Checks are grouped
by the part of that alignment they protect: objects, coherence, coverage, and
fibers.
"""
from __future__ import annotations

from typing import Dict, List, Tuple

# --- a span's shape --------------------------------------------------------
#
# Each entry is a span   paper-leg  <--  apex  -->  lean-leg.
# Its span_status says which shape that span has.
SPAN_SHAPE: Dict[str, str] = {
    "coherent": "coherent span",
    "paper_half": "half-span (paper leg)",
    "lean_half": "half-span (lean leg)",
    "incoherent": "incoherent span",
}


def span_shape(span_status: str) -> str:
    return SPAN_SHAPE.get(span_status, span_status)


# --- checks by alignment family -------------------------------------------
#
# family key -> (label, the alignment condition it enforces)
FAMILY_LABEL: Dict[str, Tuple[str, str]] = {
    "object": ("object", "objects are well-defined and kind-preserving"),
    "coherence": ("coherence", "the dependency order is respected"),
    "coverage": ("coverage", "the Lean side covers the paper side"),
    "fiber": ("fiber", "shared formalizations and fan-out"),
}

CHECK_FAMILY: Dict[str, str] = {
    "C1": "object", "C2": "object", "C3": "object", "C4": "object",
    "C8": "object", "C10": "object", "C13": "object",
    "C15": "object",
    "C12": "coherence",
    "C6": "coverage", "C7": "coverage",
    "C5": "fiber",
}

# Order families are reported in (objects, then order/coherence, then coverage).
FAMILY_ORDER: List[str] = ["object", "coherence", "coverage", "fiber"]


def check_family(code: str) -> str:
    return CHECK_FAMILY.get(code, "object")


def family_label(code: str) -> str:
    """Short family label for a check code, e.g. 'arrow'."""
    return FAMILY_LABEL[check_family(code)][0]


# --- equivalent verdict ----------------------------------------------------

def equivalent_verdict(summary: Dict[str, int]) -> Tuple[str, List[str]]:
    """Return a high-level equivalent verdict from a reconciliation summary."""
    mismatch = summary.get("incoherent", 0)
    paper_only = summary.get("paper_half", 0)
    lean_only = summary.get("lean_half", 0)
    verified = summary.get("coherent", 0)
    ff = summary.get("fully_formalized_matches", 0)

    obstructions: List[str] = []
    if mismatch:
        obstructions.append(f"not well-defined: {mismatch} incoherent span(s)")
    if paper_only:
        obstructions.append(f"not full: {paper_only} unrealized paper object(s) (half-spans)")
    if lean_only:
        obstructions.append(f"not essentially surjective: {lean_only} uncovered Lean object(s) (half-spans)")
    if verified and ff < verified:
        obstructions.append(f"image not fully formalized: {verified - ff}/{verified} coherent span(s) stated but not proved")

    if not obstructions:
        headline = "paper and Lean match object-for-object"
    elif not (mismatch or paper_only or lean_only):
        headline = "paper and Lean match up to formalization status"
    else:
        headline = "paper and Lean nearly align, with obstructions"
    return headline, obstructions
