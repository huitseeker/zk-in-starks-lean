"""Core data model for span: the shared object model bridging paper and Lean.

One generic object on both sides (a `kind` distinguishes definition/lemma/
theorem/proposition/corollary/constant/remark/example/etc.).  See ../../span_checks.md and
../../notes.txt for the design rationale.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional

# Kinds that name a stated mathematical result (as opposed to prose remarks).
STATEMENT_KINDS = {
    "definition", "lemma", "theorem", "proposition", "corollary",
    "claim", "conjecture", "assumption", "axiom",
}

# Kind compatibility (NOT equality): a paper kind may map to any Lean kind in
# its set.  Used by reconciliation (mismatch detection) and checks C3/C10.
KIND_COMPAT: Dict[str, set] = {
    "theorem": {"theorem", "lemma", "proposition", "corollary", "claim"},
    "lemma": {"lemma", "theorem", "proposition", "corollary", "claim"},
    "proposition": {"proposition", "lemma", "theorem", "claim"},
    "corollary": {"corollary", "lemma", "theorem", "claim"},
    "claim": {"claim", "lemma", "theorem", "proposition", "corollary"},
    "conjecture": {"conjecture", "theorem", "lemma", "proposition"},
    "definition": {"definition", "notation", "convention"},
    "constant": {"definition"},
    "remark": {"remark", "definition", "convention", "notation"},
    "example": {"example", "definition", "lemma", "theorem", "proposition"},
    "notation": {"notation", "definition"},
    "convention": {"convention", "definition", "notation"},
    "assumption": {"assumption", "axiom", "definition"},
    "axiom": {"axiom", "assumption"},
}

KIND_COMPAT_DOC = (
    "result kinds theorem/lemma/proposition/corollary/claim are mutually "
    "compatible; conjecture may map to a proved result; definition-like kinds "
    "include definition/notation/convention; premise kinds include "
    "assumption/axiom; constant~definition; "
    "remark~{remark,definition,convention,notation}; example may map to an "
    "example, definition, or result. Mismatch iff a ref id is missing or no "
    "ref is kind-compatible."
)


def kinds_compatible(paper_kind: str, lean_kind: str) -> bool:
    return lean_kind in KIND_COMPAT.get(paper_kind, {paper_kind})


@dataclass
class Status:
    """Two-level formalization status.

    statement_ok: \\leanok on the statement.
    proof_ok:     \\leanok inside the proof; None for definitions (no proof).
    """

    statement_ok: bool
    proof_ok: Optional[bool]

    def label(self) -> str:
        if self.proof_ok:
            return "proved"
        if self.statement_ok:
            return "defined" if self.proof_ok is None else "stated"
        return "none"

    def fully_ok(self) -> bool:
        return self.statement_ok and (self.proof_ok in (True, None))

    def to_dict(self) -> dict:
        return {
            "statement_ok": self.statement_ok,
            "proof_ok": self.proof_ok,
            "label": self.label(),
        }


@dataclass
class LeanNode:
    """A Lean-side object parsed from raw Lean source."""

    id: str
    kind: str
    title: str
    statement: str
    proof: Optional[str]
    decls: List[str]
    status: Status
    section: Optional[str] = None
    source: Optional[str] = None

    def to_dict(self) -> dict:
        d = {
            "id": self.id,
            "kind": self.kind,
            "title": self.title,
            "statement": self.statement,
            "decls": self.decls,
            "status": self.status.to_dict(),
        }
        if self.source:
            d["source"] = self.source
        return d


@dataclass
class PaperObject:
    """An object parsed from a paper label (paper spine)."""

    id: str
    kind: str
    line: int
    section: Optional[str] = None
    env: Optional[str] = None          # enclosing amsthm env, if any
    label: Optional[str] = None        # adjacent \label, if any
    title: Optional[str] = None        # env title, if any
    statement: Optional[str] = None    # the human statement (env body), if any
    source: Optional[str] = None

    def location(self) -> dict:
        d = {"section": self.section, "line": self.line, "env": self.env}
        if self.source:
            d["source"] = self.source
        return d

    def to_dict(self) -> dict:
        d = {
            "id": self.id,
            "kind": self.kind,
            "title": self.title,
            "statement": self.statement,
            "location": self.location(),
        }
        if self.source:
            d["source"] = self.source
        return d


@dataclass
class LedgerEntry:
    """One reconciled entry in the .lea ledger: an *alignment span* -- an apex
    (the aligned concept) with a paper leg (`paper_ids`) and a lean leg
    (`lean_ids`).  `span_status` is its shape."""

    id: str
    kind: str
    title: str
    paper_ids: List[str]
    lean_ids: List[str]
    lean_decls: List[str]
    paper_location: Optional[dict]
    status: str
    fully_formalized: bool
    span_status: str          # coherent | paper_half | lean_half | incoherent
    note: Optional[str] = None
    statement: Optional[str] = None
    missing_lean_ids: List[str] = field(default_factory=list)
    ambiguous_lean_refs: List[str] = field(default_factory=list)
    paper_sources: List[str] = field(default_factory=list)
    lean_sources: List[str] = field(default_factory=list)

    def to_dict(self) -> dict:
        d = {
            "id": self.id,
            "kind": self.kind,
            "title": self.title,
            "paper_ids": self.paper_ids,
            "lean_ids": self.lean_ids,
            "lean_decls": self.lean_decls,
            "paper_location": self.paper_location,
            "status": self.status,
            "fully_formalized": self.fully_formalized,
            "span_status": self.span_status,
        }
        if self.missing_lean_ids:
            d["missing_lean_ids"] = self.missing_lean_ids
        if self.ambiguous_lean_refs:
            d["ambiguous_lean_refs"] = self.ambiguous_lean_refs
        if self.paper_sources:
            d["paper_sources"] = self.paper_sources
        if self.lean_sources:
            d["lean_sources"] = self.lean_sources
        if self.note:
            d["note"] = self.note
        if self.statement:
            d["statement"] = self.statement
        return d


@dataclass
class Finding:
    """A single check result."""

    code: str
    severity: str  # error | warn | info
    message: str
    where: Optional[str] = None

    def to_dict(self) -> dict:
        return {
            "code": self.code,
            "severity": self.severity,
            "message": self.message,
            "where": self.where,
        }
