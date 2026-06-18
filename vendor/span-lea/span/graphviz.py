"""Emit native span dependency graphs as Graphviz DOT.

Node fill encodes the statement KIND: definitions get their own (blue) colour,
external premises are rose/red, and result kinds are shades of one green
family (darkest theorem ... lightest lemma).  Lean half-spans are greyed; paper
half-spans appear as orange note boxes.  Edges are supplied by the native
dependency extraction pipeline.
"""
from __future__ import annotations

import re
import textwrap
from collections import Counter

# Fill colour by kind.  Definitions are a distinct (blue) family; assumptions
# and axioms are rose/red external premises; the result kinds are a green ramp.
KIND_FILL = {
    "definition": "#90CAF9",   # blue -- a different colour family entirely
    "constant": "#90CAF9",     # paper "constant" reads as a Lean definition
    "notation": "#90CAF9",
    "convention": "#90CAF9",
    "assumption": "#FFCDD2",   # rose -- external premise
    "axiom": "#EF9A9A",        # stronger rose/red -- formal axiom
    "theorem": "#66BB6A",      # green, strongest
    "proposition": "#A5D6A7",  # green, mid
    "corollary": "#BEE3BF",    # green, mid-light
    "lemma": "#C8E6C9",        # green, lightest
    "claim": "#C8E6C9",
    "conjecture": "#FFF59D",    # yellow -- result-like but not necessarily proved
    "remark": "#E1BEE7",        # purple -- prose/meta object
    "example": "#FFE0B2",       # orange -- illustrative object
}
DEFAULT_FILL = "#FFFFFF"
LEAN_ONLY_FILL = "#ECECEC"     # light grey -- in Lean but not in the paper
PAPER_ONLY_FILL = "#FFE0B2"    # orange -- in the paper but not in Lean

LEGEND_KIND_ORDER = [
    "definition", "constant", "notation", "convention", "assumption", "axiom",
    "theorem", "proposition", "corollary", "lemma", "claim", "conjecture",
    "remark", "example",
]


def _fill(kind: str) -> str:
    return KIND_FILL.get(kind, DEFAULT_FILL)


def _esc(s):
    return (s or "").replace("\\", "\\\\").replace('"', '\\"')


_MATH = [
    (r"\\left", ""), (r"\\right", ""),
    (r"\\frac\{([^{}]*)\}\{([^{}]*)\}", r"(\1)/(\2)"),
    (r"\\sqrt", "√"), (r"\\geq?", "≥"), (r"\\leq?", "≤"),
    (r"\\Theta", "Θ"), (r"\\Omega", "Ω"), (r"\\times", "×"), (r"\\cdot", "·"),
    (r"\\square", "□"), (r"\\lfloor", "⌊"), (r"\\rfloor", "⌋"),
    (r"\\lceil", "⌈"), (r"\\rceil", "⌉"), (r"\\delta", "δ"), (r"\\mathbb P", "P"),
    (r"\\,|\\!|\\;|\\:|\\quad|\\qquad", " "), (r"\\\\", " "),
]


def _humanize(s, width=34, maxlen=170):
    """Light LaTeX -> readable-text cleanup for node labels, wrapped + escaped."""
    if not s:
        return ""
    s = (s.replace("\\[", " ").replace("\\]", " ")
          .replace("\\(", "").replace("\\)", "").replace("$", ""))
    for pat, rep in _MATH:
        s = re.sub(pat, rep, s)
    s = re.sub(r"\s+", " ", s).strip()
    if len(s) > maxlen:
        s = s[:maxlen - 1].rstrip() + "…"
    lines = textwrap.wrap(s, width) or [s]
    return "\\n".join(_esc(ln) for ln in lines)


def _legend(used_kinds=None, show_lean_half=False, show_paper_half=False,
            edge_kinds=None, anchor=None):
    def box(fill, text, color="#777777"):
        return (
            f'<tr><td align="left" colspan="2" border="1" color="{color}" '
            f'bgcolor="{fill}" cellpadding="5">{text}</td></tr>'
        )

    used_kinds = set(used_kinds or [])
    edge_kinds = set(edge_kinds or [])
    solid, dash = "&#9474;", "&#9482;"  # | and dashed |
    rows = []
    for kind in LEGEND_KIND_ORDER:
        if kind in used_kinds:
            rows.append(box(KIND_FILL[kind], kind))
    for kind in sorted(used_kinds - set(LEGEND_KIND_ORDER)):
        rows.append(box(_fill(kind), kind))
    if show_lean_half:
        rows.append(box(LEAN_ONLY_FILL, "Lean half-span"))
    if show_paper_half:
        rows.append(box(PAPER_ONLY_FILL, "paper half-span", "#e65100"))

    edge_options = [
        ("statement", "#555555", solid, "statement dep"),
        ("proof", "#bbbbbb", dash, "proof dep"),
        ("forward_proof", "#e65100", dash, "forward proof dep"),
    ]
    edge_rows = [(c, line, txt) for kind, c, line, txt in edge_options if kind in edge_kinds]
    if rows and edge_rows:
        rows.append('<tr><td colspan="2" height="7"></td></tr>')
    rows.extend(
        f'<tr><td align="center" cellpadding="2"><font color="{c}" point-size="9">'
        f'&#9650;<br/>{line}</font></td>'
        f'<td align="left" cellpadding="3">{txt}</td></tr>'
        for c, line, txt in edge_rows
    )
    if not rows:
        return []
    cells = "".join(rows)
    lines = [
        '  legend [shape=plaintext, margin=0, label=<'
        '<table border="0" cellborder="0" cellspacing="3" cellpadding="1">'
        '<tr><td align="left" colspan="2"><font point-size="10"><b>legend</b></font></td></tr>'
        + cells + "</table>>];"
    ]
    if anchor:
        lines.append(f'  "{_esc(anchor)}" -> legend [style=invis, arrowhead=none, weight=20];')
    return lines


def _header():
    return [
        "digraph span {",
        "  rankdir=BT;",
        '  node [shape=box, style=filled, fontname="Helvetica", fontsize=10];',
        '  edge [color="#777777"];',
    ]


def _node_keyer(lean_nodes):
    counts = Counter(n.id for n in lean_nodes if n.id)

    def key(n):
        if counts[n.id] <= 1:
            return n.id
        src = getattr(n, "source", None) or "lean"
        return f"{src}:{n.id}"

    by_id = {}
    for n in lean_nodes:
        if not n.id:
            continue
        by_id.setdefault(n.id, []).append(n)
    return key, by_id


def to_dot(lean_nodes, entries=None, edges=None, owner_labels=None, short_labels=False) -> str:
    """Lean dependency graph, nodes filled by kind (grey if Lean half-span)."""
    lean_only = set()
    if entries:
        for e in entries:
            if e.span_status == "lean_half":
                lean_only.update(e.lean_ids)
    key, _by_id = _node_keyer(lean_nodes)
    node_key = {n.id: key(n) for n in lean_nodes if n.id}
    lines = _header()
    used_kinds, edge_kinds = set(), set()
    show_lean_half = False
    for n in lean_nodes:
        if not n.id:
            continue
        if n.id in lean_only:
            fill = LEAN_ONLY_FILL
            show_lean_half = True
        else:
            fill = _fill(n.kind)
            used_kinds.add(n.kind)
        if short_labels:
            title = (owner_labels or {}).get(n.id, n.title or n.id)
            label = f"{n.id.rsplit('.', 1)[-1]}\\n{title}"
        else:
            title = n.title or n.id
            label = f"{n.id}\\n{title}"
        lines.append(f'  "{key(n)}" [label="{_esc(label)}", fillcolor="{fill}"];')
    if edges is not None:
        for q, p in sorted(edges):
            if q in node_key and p in node_key:
                lines.append(f'  "{node_key[q]}" -> "{node_key[p]}" [color="#555555"];')
                edge_kinds.add("statement")
    lines += _legend(
        used_kinds=used_kinds,
        show_lean_half=show_lean_half,
        edge_kinds=edge_kinds,
    )
    lines.append("}")
    return "\n".join(lines)


def _img_node(node_id, fill, items):
    """A plaintext node whose label is one or more statement images stacked
    vertically.  ``items`` is a list of ``(caption, png)``; a non-empty caption
    labels that image."""
    rows = []
    for cap, png in items:
        if cap:
            rows.append(f'<tr><td align="left"><font point-size="9" '
                        f'color="#555555"><b>{cap}</b></font></td></tr>')
        rows.append(f'<tr><td><img src="{png}"/></td></tr>')
    return (f'  "{node_id}" [shape=plaintext, label=<'
            f'<table border="0" cellborder="0" cellspacing="0" cellpadding="6" '
            f'bgcolor="{fill}">{"".join(rows)}</table>>];')


def _render_body(owner, paper_by_id, body, num=None):
    prefix = f"\\textbf{{({num})}}\\quad " if num else ""
    math_prefix = f"\\text{{\\textbf{{({num})}}}}\\quad " if num else ""
    o = paper_by_id.get(owner)
    env = (o.env if o else "") or ""
    stripped = (body or "").strip()
    if env in ("displaymath", "equation", "equation*"):
        return f"\\[{math_prefix}{stripped}\\]"
    if env in ("align", "align*"):
        return f"\\begin{{align*}}{math_prefix}{stripped}\\end{{align*}}"
    if env in ("multline", "multline*"):
        return f"\\begin{{multline*}}{math_prefix}{stripped}\\end{{multline*}}"
    return prefix + (body or "")


def to_dot_paper(lean_nodes, paper_objs, entries, numbered=True, render=None,
                 edges=None, include_lean_halves=True,
                 highlight_forward_proofs=True, owner_order=None) -> str:
    """Paper-facing dependency graph: one node per paper object.

    This collapses every Lean declaration into the paper object that realizes it
    -- so the graph has
    one box per thing the paper names (its reading-order number + statement),
    not per Lean lemma.  Lean declarations with no paper object survive as grey
    Lean half-span nodes (so dependency chains routed through them are kept), and
    paper objects with no Lean appear as orange paper half-spans.

    Passing ``edges=(statement_edges, proof_edges)`` supplies an already
    projected native edge set.  Statements come from the paper, falling back to
    the Lean spine; with `render` they are typeset to images.
    """
    pos = {o.id: i + 1 for i, o in enumerate(paper_objs)}
    paper_by_id = {o.id: o for o in paper_objs}

    # raw decl -> owning display object (from ledger entries).  Paper entries
    # own their paper label; curated lean_half entries own their ledger id.
    decl_owner, paper_kind, paper_entry_ids = {}, {}, []
    entry_by_owner = {}
    paper_half = []
    curated_leanhalf = {}
    for e in (entries or []):
        if e.paper_ids:
            paper_entry_ids.extend(e.paper_ids)
            entry_by_owner[e.paper_ids[0]] = e
            for d in (e.lean_decls or e.lean_ids):
                decl_owner.setdefault(d, e.paper_ids[0])
            if e.span_status == "paper_half":
                paper_half.append(e.paper_ids[0])
        elif e.span_status == "lean_half":
            owner = e.id
            entry_by_owner[owner] = e
            curated_leanhalf[owner] = e
            paper_kind[owner] = e.kind
            for d in (e.lean_decls or e.lean_ids):
                decl_owner.setdefault(d, owner)
    for o in paper_objs:
        paper_kind[o.id] = o.kind

    # each Lean node -> the paper object owning any of its decls.  In curated
    # spines, unowned Lean nodes can be kept as grey half-spans; in raw-Lean
    # elaborator-derived graphs, those helper declarations are traversed by Lean
    # and then omitted from the paper-facing display.
    node_owner, leanhalf = {}, {}
    for n in lean_nodes:
        if not n.id:
            continue
        own = next((decl_owner[d] for d in n.decls if d in decl_owner), None)
        if own is None:
            if not include_lean_halves:
                continue
            own = "lean::" + n.id
            leanhalf[own] = n
        elif own in curated_leanhalf:
            leanhalf.setdefault(own, n)
        node_owner[n.id] = own

    if edges is not None:
        stmt_edges, proof_edges = (set(edges[0]), set(edges[1]))
    else:
        stmt_edges, proof_edges = set(), set()

    def statement_for(owner):
        e = entry_by_owner.get(owner)
        if e and getattr(e, "statement", None):
            return e.statement
        if owner in curated_leanhalf:
            return curated_leanhalf[owner].title or owner
        if owner in leanhalf:
            n = leanhalf[owner]
            return n.statement or n.title or owner[6:]
        o = paper_by_id.get(owner)
        if o and o.statement:
            return o.statement
        for n in lean_nodes:           # fall back to the Lean spine statement
            if n.id and node_owner.get(n.id) == owner and n.statement:
                return n.statement
        return (o.title if o and o.title else owner)

    # the full node set: ledger paper objects in paper order, then Lean half-spans
    # in stable order.
    paper_owner_set = set(paper_entry_ids) or {ow for ow in node_owner.values() if ow not in leanhalf}
    paper_owners = [o.id for o in paper_objs if o.id in paper_owner_set]
    paper_owners += sorted(paper_owner_set - set(paper_owners))
    owners = paper_owners + sorted(set(leanhalf) | set(curated_leanhalf))
    if owner_order:
        wanted = [owner for owner in owner_order if owner in owners]
        seen = set(wanted)
        owners = wanted + [owner for owner in owners if owner not in seen]

    lines = _header()
    used_kinds, edge_kinds = set(), set()
    show_lean_half = False
    show_paper_half = False
    for owner in owners:
        is_leanhalf = owner in leanhalf or owner in curated_leanhalf
        is_paperhalf = owner in paper_half
        num = None if is_leanhalf else pos.get(owner)
        body = statement_for(owner)
        png = render(_render_body(owner, paper_by_id, body, num)) if render else None
        if is_leanhalf:
            fill = LEAN_ONLY_FILL
            show_lean_half = True
        elif is_paperhalf:
            fill = PAPER_ONLY_FILL
            show_paper_half = True
        else:
            kind = paper_kind.get(owner, "")
            fill = _fill(kind)
            if kind:
                used_kinds.add(kind)
        border = ' color="#e65100", penwidth=2' if is_paperhalf else ""
        if png:
            lines.append(_img_node(owner, fill, [("", png)])[:-2] + border + "];")
        else:
            title = (
                (curated_leanhalf[owner].title if owner in curated_leanhalf else leanhalf[owner].title)
                if is_leanhalf
                else (paper_by_id[owner].title if owner in paper_by_id and paper_by_id[owner].title else owner)
            )
            label = (f"({num}) " if num else "") + _humanize(body if body else title)
            shape = "shape=note, " if is_paperhalf else ""
            lines.append(f'  "{owner}" [{shape}label="{label}", fillcolor="{fill}"{border}];')

    for q, p in sorted(stmt_edges):
        lines.append(f'  "{q}" -> "{p}" [color="#555555"];')
        edge_kinds.add("statement")
    proof_display = {}
    for q, p in sorted(proof_edges):
        style = 'style=dashed, color="#bbbbbb"'
        edge = (q, p)
        if highlight_forward_proofs and pos.get(p) and pos.get(q) and pos[p] < pos[q]:
            style = 'style=dashed, color="#e65100", penwidth=2'
            # A direct two-cycle cannot be drawn with both arrows going upward.
            # For the figure, show the forward-declaration resolution arrow
            # upward and let it override the duplicate reverse proof edge.
            if (p, q) in proof_edges:
                edge = (p, q)
        if proof_display.get(edge) != 'style=dashed, color="#e65100", penwidth=2':
            proof_display[edge] = style
    for (q, p), style in sorted(proof_display.items()):
        lines.append(f'  "{q}" -> "{p}" [{style}];')
        edge_kinds.add("forward_proof" if "#e65100" in style else "proof")
    legend_anchor = paper_half[0] if paper_half else (owners[-1] if owners else None)
    lines += _legend(
        used_kinds=used_kinds,
        show_lean_half=show_lean_half,
        show_paper_half=show_paper_half,
        edge_kinds=edge_kinds,
        anchor=legend_anchor,
    )
    lines.append("}")
    return "\n".join(lines)
