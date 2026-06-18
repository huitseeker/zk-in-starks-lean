"""span command-line interface.

Commands: build, check, compare, stats, graph, lean, paper.
Run ``span --help`` or ``span <cmd> --help``.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import sys
from collections import Counter
from difflib import SequenceMatcher

from . import __version__
from .checks import (analyze_order_from_edges, check_latex_compiles,
                     check_order_from_edges, run_checks)
from .graphviz import to_dot, to_dot_paper
from .lean_decls import check_lean_decls
from .lean_deps import (derive_lean_edges_from_lean_nodes,
                        derive_paper_edges_from_lean, transitive_reduce_edges)
from .lean_parser import parse_lean_sources
from .model import Finding, KIND_COMPAT, KIND_COMPAT_DOC
from .paper_graph import (derive_native_paper_graph_edges_with_provenance,
                          derive_native_paper_graph_order,
                          derive_native_paper_order_edges)
from .paper_parser import parse_papers
from .reconcile import _slug, build_ledger_dict, reconcile, reconcile_with_ledger, summarize
from .stats import compute_stats
from .vocabulary import (CHECK_FAMILY, FAMILY_LABEL, FAMILY_ORDER, SPAN_SHAPE,
                         equivalent_verdict, family_label, span_shape)


# --- project resolution ----------------------------------------------------

def find_project(start=None):
    d = os.path.abspath(start or os.getcwd())
    while True:
        if os.path.isdir(os.path.join(d, "latex")) and os.path.isdir(os.path.join(d, "lean")):
            return d
        parent = os.path.dirname(d)
        if parent == d:
            return None
        d = parent


def lean_name(root):
    lf = os.path.join(root, "lean", "lakefile.toml")
    if os.path.exists(lf):
        m = re.search(r'name\s*=\s*"([^"]+)"', open(lf).read())
        if m:
            return m.group(1)
    return "lean"


def resolve(args):
    root = args.project or find_project()
    if not root:
        sys.exit(
            "span: no project found (need latex/ and "
            "lean/). Pass --project."
        )
    papers = args.paper or [os.path.join(root, "latex", "main.tex")]
    lean_mode = "source"
    lean_inputs = args.lean_source if args.lean_source else [os.path.join(root, "lean")]
    out = args.out or os.path.join(root, "build")
    return root, papers, lean_inputs, lean_mode, out


def _output_name(papers, lean_inputs):
    corpus = _is_corpus(papers, lean_inputs)
    return "corpus.lea" if corpus else os.path.splitext(os.path.basename(papers[0]))[0] + ".lea"


def _default_ledger(args, papers, lean_inputs, lean_mode, out):
    if args.ledger:
        return args.ledger
    path = os.path.join(out, _output_name(papers, lean_inputs))
    return path if os.path.exists(path) else None


def _sources(root, paths):
    return [os.path.relpath(os.path.abspath(p), root) for p in paths]


def load(root, papers, lean_inputs, lean_mode="source", notes=None, ledger_path=None,
         include_uncovered_lean=True):
    corpus = len(papers) > 1 or len(lean_inputs) > 1
    lean_sources = _sources(root, lean_inputs) if corpus else None
    paper_sources = _sources(root, papers) if corpus else None
    lean = parse_lean_sources(lean_inputs, sources=lean_sources)
    objs = parse_papers(papers, sources=paper_sources)
    ledger = None
    if ledger_path:
        ledger = json.load(open(ledger_path))
    entries = (
        reconcile_with_ledger(lean, objs, ledger, notes=notes,
                              include_uncovered_lean=include_uncovered_lean)
        if ledger else reconcile(lean, objs, notes=notes,
                                 include_uncovered_lean=include_uncovered_lean)
    )
    return lean, objs, entries


def _include_uncovered_lean(args, lean_mode):
    return bool(getattr(args, "full_lean_coverage", False))


def _is_corpus(papers, lean_inputs):
    return len(papers) > 1 or len(lean_inputs) > 1


def _print_coproduct_context(papers, lean_inputs):
    if not _is_corpus(papers, lean_inputs):
        return
    pword = "summand" if len(papers) == 1 else "summands"
    lword = "summand" if len(lean_inputs) == 1 else "summands"
    print(
        "  coproduct span: "
        f"PaperCorpus ({len(papers)} paper {pword}) <-- Alignment --> "
        f"LeanCorpus ({len(lean_inputs)} Lean {lword})"
    )


def _load_notes(root):
    nf = os.path.join(root, "span_notes.json")
    if os.path.exists(nf):
        try:
            return json.load(open(nf))
        except Exception:
            return {}
    return {}


def _write_json(path, data):
    tmp = path + ".tmp"
    with open(tmp, "w") as fh:
        json.dump(data, fh, indent=2)
        fh.write("\n")
    os.replace(tmp, path)


def _ledger_paper_graph(ledger_path):
    if not ledger_path:
        return {}
    try:
        ledger = json.load(open(ledger_path))
    except Exception:
        return {}
    graph = ledger.get("graph") or {}
    if isinstance(graph, dict) and "paper_facing" in graph:
        graph = graph.get("paper_facing") or {}
    return graph if isinstance(graph, dict) else {}


def _sanitize_ledger_graph(graph):
    """Keep project-specific native graph display config, not legacy edge lists."""
    if not isinstance(graph, dict):
        return None
    paper_graph = graph.get("paper_facing") if "paper_facing" in graph else graph
    if not isinstance(paper_graph, dict):
        return None
    keep = {}
    for key in ("description", "display_policy", "highlight_forward_proofs"):
        if key in paper_graph:
            keep[key] = paper_graph[key]
    return {"paper_facing": keep} if keep else None


def _ledger_owned_lean_nodes(lean_nodes, entries):
    owner_by_decl = {}
    for e in entries or []:
        if e.span_status == "paper_half":
            continue
        if e.paper_ids:
            owner = e.paper_ids[0]
        elif e.span_status == "lean_half":
            owner = e.id
        else:
            continue
        for d in e.lean_decls or e.lean_ids:
            owner_by_decl.setdefault(d, owner)

    selected = []
    owner_labels = {}
    for n in lean_nodes:
        owners = [owner_by_decl[d] for d in n.decls if d in owner_by_decl]
        if not owners:
            continue
        selected.append(n)
        owner_labels[n.id] = ",".join(sorted(set(owners)))
    return selected, owner_labels


def _lean_query_dir(root, lean_inputs):
    if len(lean_inputs) == 1:
        path = lean_inputs[0]
        return path if os.path.isdir(path) else os.path.dirname(path)
    return os.path.join(root, "lean")


def _native_order_findings(root, papers, objs, entries, lean_inputs):
    stmt_edges, proof_edges, findings = derive_native_paper_order_edges(
        papers, objs, entries, _lean_query_dir(root, lean_inputs),
    )
    errors = [f for f in findings if f.severity == "error"]
    if errors:
        return [
            Finding(
                "C12", "warn",
                "native statement-order check skipped because Lean edge "
                f"derivation could not run: {errors[0].message}",
            )
        ]
    return check_order_from_edges(objs, entries, stmt_edges, proof_edges)


def _report(findings):
    order = {"error": 0, "warn": 1, "info": 2}
    for fnd in sorted(findings, key=lambda x: order[x.severity]):
        loc = f" ({fnd.where})" if fnd.where else ""
        print(f"  [{fnd.severity.upper():5}] {fnd.code} [{family_label(fnd.code)}] {fnd.message}{loc}")
    c = Counter(fnd.severity for fnd in findings)
    # Which alignment families have outstanding errors/warnings?
    broken = Counter(family_label(f.code) for f in findings if f.severity in ("error", "warn"))
    families = "; ".join(f"{fam} {n}" for fam, n in broken.items()) if broken else "all clear"
    print(f"  checks: {c['error']} error, {c['warn']} warn, {c['info']} info  |  alignment: {families}")
    return c["error"]


def _print_verdict(summary):
    """Print the high-level equivalent verdict."""
    head, obstructions = equivalent_verdict(summary)
    print(f"  alignment -- {head}")
    for o in obstructions:
        print(f"     - {o}")


# --- commands ---------------------------------------------------------------

def cmd_build(args):
    """Parse both sides, reconcile, and write the .lea ledger (+ spines) to build/."""
    root, papers, lean_inputs, lean_mode, out = resolve(args)
    notes = _load_notes(root)
    ledger_path = _default_ledger(args, papers, lean_inputs, lean_mode, out)
    lean, objs, entries = load(root, papers, lean_inputs, lean_mode,
                               notes=notes, ledger_path=ledger_path,
                               include_uncovered_lean=_include_uncovered_lean(args, lean_mode))
    os.makedirs(out, exist_ok=True)
    paper_names = _sources(root, papers)
    lean_names = _sources(root, lean_inputs)
    led = build_ledger_dict(lean, objs, entries, paper_names, lean_names)
    if ledger_path:
        try:
            old_ledger = json.load(open(ledger_path))
            graph = _sanitize_ledger_graph(old_ledger.get("graph"))
            if graph:
                led["graph"] = graph
        except Exception:
            pass
    corpus = _is_corpus(papers, lean_inputs)
    name = _output_name(papers, lean_inputs)
    _write_json(os.path.join(out, name), led)
    if not args.no_spines:
        _write_json(
            os.path.join(out, "lean_spine.json"),
            {"source": "lean", "nodes": [n.to_dict() for n in lean]},
        )
        _write_json(
            os.path.join(out, "paper_spine.json"),
            ({"source": "latex", "documents": paper_names,
              "objects": [o.to_dict() for o in objs]}
             if len(papers) > 1 else
             {"source": "latex", "document": os.path.basename(papers[0]),
              "objects": [o.to_dict() for o in objs]}),
        )
    print(f"span build -> {os.path.join(out, name)}")
    print("  lean spine: raw Lean declarations (--lean-source)")
    _print_coproduct_context(papers, lean_inputs)
    print("  " + json.dumps(led["summary"]))
    _print_verdict(led["summary"])
    findings = run_checks(lean, objs, entries, ledger_refs=bool(ledger_path))
    findings += _native_order_findings(root, papers, objs, entries, lean_inputs)
    if args.decls:
        findings += check_lean_decls(lean, _lean_query_dir(root, lean_inputs))
    if args.latex:
        for paper in papers:
            findings += check_latex_compiles(paper)
    return 1 if _report(findings) else 0


def cmd_check(args):
    """Run the verification suite. Nonzero exit on errors (or warnings with --strict)."""
    root, papers, lean_inputs, lean_mode, out = resolve(args)
    ledger_path = _default_ledger(args, papers, lean_inputs, lean_mode, out)
    lean, objs, entries = load(root, papers, lean_inputs, lean_mode,
                               ledger_path=ledger_path,
                               include_uncovered_lean=_include_uncovered_lean(args, lean_mode))
    print("  lean spine: raw Lean declarations (--lean-source)")
    _print_coproduct_context(papers, lean_inputs)
    findings = run_checks(lean, objs, entries, ledger_refs=bool(ledger_path))
    findings += _native_order_findings(root, papers, objs, entries, lean_inputs)
    if args.decls:
        findings += check_lean_decls(lean, _lean_query_dir(root, lean_inputs))
    if args.latex:
        for paper in papers:
            findings += check_latex_compiles(paper)
    nerr = _report(findings)
    if args.strict and any(f.severity == "warn" for f in findings):
        return 1
    return 1 if nerr else 0


def cmd_compare(args):
    """Print the paper<->Lean alignment table; optionally diff against an existing .lea."""
    root, papers, lean_inputs, lean_mode, out = resolve(args)
    ledger_path = _default_ledger(args, papers, lean_inputs, lean_mode, out)
    lean, objs, entries = load(root, papers, lean_inputs, lean_mode,
                               ledger_path=ledger_path,
                               include_uncovered_lean=_include_uncovered_lean(args, lean_mode))
    print("  lean spine: raw Lean declarations (--lean-source)")
    _print_coproduct_context(papers, lean_inputs)
    mark = {"coherent": "OK ", "paper_half": " P ", "lean_half": "  L", "incoherent": "!! "}
    rows = [
        (mark[e.span_status], ",".join(e.paper_ids) or "-", ",".join(e.lean_ids) or "-",
         e.status, e.title)
        for e in entries
    ]
    w1 = max([len(r[1]) for r in rows] + [5])
    w2 = max([len(r[2]) for r in rows] + [4])
    print(f"{'':3} {'paper (leg)':<{w1}}  {'lean (leg)':<{w2}}  status")
    for mk, p, l, st, title in rows:
        print(f"{mk} {p:<{w1}}  {l:<{w2}}  {st:<7} {title}")
    print("\n  span statuses:  "
          + "   ".join(f"{mark[k].strip() or '·'}={span_shape(k)}" for k in
                       ("coherent", "paper_half", "lean_half", "incoherent")))
    print("  " + json.dumps(summarize(entries)))
    _print_verdict(summarize(entries))
    if args.against and os.path.exists(args.against):
        old = json.load(open(args.against))
        old_ids = {e["id"] for e in old.get("entries", [])}
        new_ids = {e.id for e in entries}
        added, removed = sorted(new_ids - old_ids), sorted(old_ids - new_ids)
        if added:
            print("  added:", added)
        if removed:
            print("  removed:", removed)
        if not added and not removed:
            print(f"  entry set unchanged vs {args.against}")
    return 0


def cmd_stats(args):
    """Summarize statistics from the paper, the Lean spine, and the alignment."""
    root, papers, lean_inputs, lean_mode, out = resolve(args)
    ledger_path = _default_ledger(args, papers, lean_inputs, lean_mode, out)
    lean, objs, entries = load(root, papers, lean_inputs, lean_mode,
                               ledger_path=ledger_path,
                               include_uncovered_lean=_include_uncovered_lean(args, lean_mode))
    s = compute_stats(lean, objs, entries, papers, _lean_query_dir(root, lean_inputs), lean_inputs)
    if args.json:
        print(json.dumps(s, indent=2))
        return 0
    print("  lean spine: raw Lean declarations (--lean-source)")
    _print_coproduct_context(papers, lean_inputs)
    for section in ("paper", "lean", "alignment"):
        print(f"{section}:")
        for k, v in s[section].items():
            print(f"  {k}: {v}")
    _print_verdict(s["alignment"])
    return 0


def cmd_graph(args):
    """Emit a native paper-facing or Lean-facing dependency graph as Graphviz DOT."""
    root, papers, lean_inputs, lean_mode, out = resolve(args)
    ledger_path = _default_ledger(args, papers, lean_inputs, lean_mode, out)
    lean, objs, entries = load(root, papers, lean_inputs, lean_mode,
                               ledger_path=ledger_path,
                               include_uncovered_lean=_include_uncovered_lean(args, lean_mode))
    paper_facing = getattr(args, "paper_facing", False)
    ledger_graph = _ledger_paper_graph(ledger_path)
    edge_source = getattr(args, "edge_source", "auto")
    if edge_source == "auto":
        edge_source = "native" if paper_facing else "lean"
    edge_reduction = getattr(args, "edge_reduction", "auto")
    if edge_reduction == "auto":
        edge_reduction = "transitive"
    if getattr(args, "edge_provenance", None) and (not paper_facing or edge_source != "native"):
        sys.exit("span graph --edge-provenance requires --paper-facing --edge-source native")

    render = None
    if args.render:
        if not paper_facing:
            sys.exit("span graph --render is supported for --paper-facing graphs")
        from .latexrender import build_preamble, has_renderer, render_statement
        if not has_renderer():
            sys.exit("span graph --render: needs LaTeX (latex+dvipng or "
                     "pdflatex+pdftoppm/pdftocairo). Install a TeX distribution.")
        os.makedirs(out, exist_ok=True)
        imgdir = os.path.join(out, "stmt_img")
        preamble = build_preamble(papers[0])
        render = lambda body: render_statement(body, preamble, imgdir, varwidth=125)  # noqa: E731

    edge_audit = None
    lean_dir = _lean_query_dir(root, lean_inputs)
    if paper_facing:
        if edge_source == "native":
            stmt_edges, proof_edges, findings, edge_audit = derive_native_paper_graph_edges_with_provenance(
                papers, objs, entries, lean_dir,
                module=getattr(args, "lean_module", None),
                reduce_edges=(edge_reduction == "transitive"),
                display_policy=ledger_graph.get("display_policy") or {},
            )
            highlight_forward_proofs = bool(ledger_graph.get("highlight_forward_proofs", True))
        elif edge_source == "lean":
            projected, findings = derive_paper_edges_from_lean(
                entries, lean_dir, module=getattr(args, "lean_module", None),
            )
            if edge_reduction == "transitive":
                before = len(projected)
                projected = transitive_reduce_edges(projected)
                findings.append(Finding(
                    "G1", "info",
                    f"transitive reduction kept {len(projected)} of {before} Lean-derived edge(s)",
                ))
            elif edge_reduction != "none":
                sys.exit(f"span graph: unknown edge reduction {edge_reduction!r}")
            stmt_edges, proof_edges = projected, set()
            highlight_forward_proofs = False
        else:
            sys.exit(f"span graph --paper-facing does not support edge source {edge_source!r}")
        for fnd in findings:
            loc = f" ({fnd.where})" if fnd.where else ""
            print(f"  [{fnd.severity.upper():5}] {fnd.code} {fnd.message}{loc}", file=sys.stderr)
        if any(fnd.severity == "error" for fnd in findings):
            return 1
        owner_order = derive_native_paper_graph_order(objs, entries, stmt_edges, proof_edges)
        dot = to_dot_paper(lean, objs, entries, numbered=not args.no_numbers,
                           render=render, edges=(stmt_edges, proof_edges),
                           include_lean_halves=False,
                           highlight_forward_proofs=highlight_forward_proofs,
                           owner_order=owner_order)
    else:
        if edge_source != "lean":
            sys.exit("span graph without --paper-facing supports only --edge-source lean")
        lean_filter = getattr(args, "lean_filter", "all")
        if lean_filter == "ledger":
            graph_lean, owner_labels = _ledger_owned_lean_nodes(lean, entries)
        elif lean_filter == "all":
            graph_lean, owner_labels = [n for n in lean if n.id], {}
        else:
            sys.exit(f"span graph: unknown Lean filter {lean_filter!r}")
        lean_edges, findings = derive_lean_edges_from_lean_nodes(
            graph_lean, lean_dir, module=getattr(args, "lean_module", None),
        )
        if edge_reduction == "transitive":
            before = len(lean_edges)
            lean_edges = transitive_reduce_edges(lean_edges)
            findings.append(Finding(
                "G1", "info",
                f"transitive reduction kept {len(lean_edges)} of {before} Lean-derived edge(s)",
            ))
        elif edge_reduction != "none":
            sys.exit(f"span graph: unknown edge reduction {edge_reduction!r}")
        for fnd in findings:
            loc = f" ({fnd.where})" if fnd.where else ""
            print(f"  [{fnd.severity.upper():5}] {fnd.code} {fnd.message}{loc}", file=sys.stderr)
        if any(fnd.severity == "error" for fnd in findings):
            return 1
        dot = to_dot(
            graph_lean, entries, edges=lean_edges,
            owner_labels=owner_labels,
            short_labels=(lean_filter == "ledger"),
        )
    if args.dot:
        open(args.dot, "w").write(dot)
        print(f"wrote {args.dot}")
    else:
        print(dot)
    if getattr(args, "edge_provenance", None):
        if edge_audit is None:
            sys.exit("span graph --edge-provenance requires --paper-facing --edge-source native")
        parent = os.path.dirname(args.edge_provenance)
        if parent:
            os.makedirs(parent, exist_ok=True)
        summary = Counter(
            (e["status"], e["display_kind"] or "none") for e in edge_audit
        )
        payload = {
            "schema": "span/edge-provenance/1",
            "edge_source": edge_source,
            "edge_reduction": edge_reduction,
            "papers": _sources(root, papers),
            "lean_inputs": _sources(root, lean_inputs),
            "ledger": os.path.relpath(os.path.abspath(ledger_path), root) if ledger_path else None,
            "summary": {
                "edges": len(edge_audit),
                "displayed": sum(1 for e in edge_audit if e["displayed"]),
                "displayed_statement": sum(1 for e in edge_audit if e["display_kind"] == "statement"),
                "displayed_proof": sum(1 for e in edge_audit if e["display_kind"] == "proof"),
                "by_status": {
                    f"{status}:{kind}": n for (status, kind), n in sorted(summary.items())
                },
            },
            "edges": edge_audit,
        }
        _write_json(args.edge_provenance, payload)
        print(f"wrote {args.edge_provenance}")
    return 0


def cmd_order(args):
    """Show the paper's statement order beside a dependency-respecting order."""
    root, papers, lean_inputs, lean_mode, out = resolve(args)
    ledger_path = _default_ledger(args, papers, lean_inputs, lean_mode, out)
    _lean, objs, entries = load(root, papers, lean_inputs, lean_mode,
                                ledger_path=ledger_path,
                                include_uncovered_lean=_include_uncovered_lean(args, lean_mode))
    stmt_edges, proof_edges, findings = derive_native_paper_order_edges(
        papers, objs, entries, _lean_query_dir(root, lean_inputs),
        module=getattr(args, "lean_module", None),
    )
    for fnd in findings:
        loc = f" ({fnd.where})" if fnd.where else ""
        print(f"  [{fnd.severity.upper():5}] {fnd.code} {fnd.message}{loc}", file=sys.stderr)
    if any(fnd.severity == "error" for fnd in findings):
        return 1
    a = analyze_order_from_edges(objs, entries, stmt_edges, proof_edges)
    doc, topo = a["doc"], a["topo"]
    w = max([len(x) for x in doc] + [11])
    print(f"{'#':>2}  {'paper order':<{w}}   {'dependency order':<{w}}")
    print(f"{'':>2}  {'-' * w}   {'-' * w}")
    for i, (d, t) in enumerate(zip(doc, topo), 1):
        mark = "" if d == t else "  <-- differs"
        print(f"{i:>2}  {d:<{w}}   {t:<{w}}{mark}")
    if a["stmt_bad"]:
        print("\nstatement-order VIOLATIONS (warn) -- a statement needs something stated later:")
        for P, qs in a["stmt_bad"].items():
            print(f"  {P}  needs: {', '.join(qs)}")
    else:
        print("\nstatement order: valid linear extension of the dependency DAG (no violations).")
    if a["proof_bad"]:
        print("forward proof dependencies (prerequisite appears later in paper order -- allowed):")
        for P, qs in a["proof_bad"].items():
            print(f"  {P}  ->  {', '.join(qs)}")
    return 1 if a["stmt_bad"] else 0


def _vocabulary_dict():
    kinds = sorted(KIND_COMPAT)
    families = {
        k: {"label": FAMILY_LABEL[k][0], "condition": FAMILY_LABEL[k][1]}
        for k in FAMILY_ORDER
    }
    return {
        "kinds": kinds,
        "kind_compatibility": {k: sorted(v) for k, v in sorted(KIND_COMPAT.items())},
        "kind_compatibility_note": KIND_COMPAT_DOC,
        "span_status": dict(SPAN_SHAPE),
        "check_families": families,
        "checks": {k: CHECK_FAMILY[k] for k in sorted(CHECK_FAMILY, key=lambda x: int(x[1:]))},
    }


def _print_vocabulary(data):
    print("recognized kinds:")
    print("  " + ", ".join(data["kinds"]))
    print("\nkind compatibility:")
    for k, vs in data["kind_compatibility"].items():
        print(f"  {k}: {', '.join(vs)}")
    print(f"  note: {data['kind_compatibility_note']}")
    print("\nspan status:")
    for k, v in data["span_status"].items():
        print(f"  {k}: {v}")
    print("\ncheck families:")
    for k, v in data["check_families"].items():
        codes = ", ".join(
            c for c, fam in sorted(data["checks"].items(), key=lambda x: int(x[0][1:]))
            if fam == k
        )
        print(f"  {v['label']}: {v['condition']} ({codes})")


def cmd_vocabulary(args):
    """Print the controlled vocabulary used by span."""
    data = _vocabulary_dict()
    if getattr(args, "json", False):
        print(json.dumps(data, indent=2))
    else:
        _print_vocabulary(data)
    return 0


def cmd_lean(args):
    """Print the Lean spine as JSON."""
    root, _papers, lean_inputs, lean_mode, _out = resolve(args)
    lean = parse_lean_sources(
        lean_inputs,
        sources=_sources(root, lean_inputs) if len(lean_inputs) > 1 else None,
    )
    print(json.dumps({"source": "lean", "nodes": [n.to_dict() for n in lean]}, indent=2))
    return 0


def cmd_paper(args):
    """Print the paper spine as JSON."""
    root, papers, _lean_inputs, _lean_mode, _out = resolve(args)
    objs = parse_papers(
        papers,
        sources=_sources(root, papers) if len(papers) > 1 else None,
    )
    d = {"source": "latex", "objects": [o.to_dict() for o in objs]}
    if len(papers) > 1:
        d["documents"] = _sources(root, papers)
    else:
        d["document"] = os.path.basename(papers[0])
    print(json.dumps(d, indent=2))
    return 0


def _norm_name(s):
    return re.sub(r"[^a-z0-9]+", "", (s or "").lower())


def _candidate_decls(obj, lean_nodes):
    target = _norm_name((obj.id or "").split(":", 1)[-1])
    title = _norm_name(obj.title or "")
    scored = []
    for n in lean_nodes:
        for decl in n.decls:
            tail = decl.rsplit(".", 1)[-1]
            ntail = _norm_name(tail)
            score = 0.0
            if target and ntail == target:
                score = 1.0
            elif target and target in ntail:
                score = 0.86
            elif title:
                score = SequenceMatcher(None, title, ntail).ratio()
            if score >= 0.78:
                scored.append((score, decl))
    scored.sort(key=lambda x: (-x[0], x[1]))
    out = []
    for _score, decl in scored:
        if decl not in out:
            out.append(decl)
    return out[:5]


def cmd_init_ledger(args):
    """Bootstrap a ledger from paper objects and raw Lean declarations."""
    root, papers, lean_inputs, lean_mode, out = resolve(args)
    os.makedirs(out, exist_ok=True)
    name = _output_name(papers, lean_inputs)
    path = args.ledger or os.path.join(out, name)
    if os.path.exists(path) and not args.force:
        sys.exit(f"span init-ledger: {path} exists; pass --force to overwrite")
    lean = parse_lean_sources(
        lean_inputs,
        sources=_sources(root, lean_inputs) if len(lean_inputs) > 1 else None,
    )
    objs = parse_papers(
        papers,
        sources=_sources(root, papers) if len(papers) > 1 else None,
    )
    entries = []
    for o in objs:
        cands = _candidate_decls(o, lean)
        row = {
            "id": _slug(o.id),
            "kind": o.kind,
            "title": o.title or o.id,
            "paper_ids": [o.id],
            "lean_decls": cands if len(cands) == 1 else [],
            "span_status": "coherent" if len(cands) == 1 else "paper_half",
        }
        if len(cands) > 1:
            row["candidate_lean_decls"] = cands
        entries.append(row)
    paper_names = _sources(root, papers)
    lean_names = _sources(root, lean_inputs)
    led = {
        "schema": "span/2" if _is_corpus(papers, lean_inputs) else "span/1",
        "generated_by": "span init-ledger",
        "summary": {
            "paper_objects": len(objs),
            "lean_nodes": len([n for n in lean if n.id]),
            "entries": len(entries),
            "coherent": sum(1 for e in entries if e["span_status"] == "coherent"),
            "paper_half": sum(1 for e in entries if e["span_status"] == "paper_half"),
            "lean_half": 0,
            "incoherent": 0,
            "fully_formalized_matches": 0,
        },
        "entries": entries,
    }
    if len(papers) > 1:
        led["papers"] = paper_names
    else:
        led["paper"] = paper_names[0]
    if len(lean_inputs) > 1:
        led["leans"] = lean_names
    else:
        led["lean"] = lean_names[0]
    _write_json(path, led)
    print(f"span init-ledger -> {path}")
    print("  " + json.dumps(led["summary"]))
    return 0


def _common(p):
    p.add_argument("--project", help="project root (default: auto-detect)")
    p.add_argument("--paper", action="append", help="labeled .tex; repeat for multiple papers (default: latex/main.tex)")
    p.add_argument("--lean-source", action="append", help="raw .lean file or directory; repeat for multiple Lean source summands (default: lean/)")
    p.add_argument("--ledger", help="existing .lea ledger to use as the curated paper-to-Lean alignment")
    p.add_argument("--out", help="output dir (default: build/)")
    p.add_argument("--full-lean-coverage", action="store_true", help="include every unaligned raw Lean declaration as a lean half-span")


def build_parser():
    p = argparse.ArgumentParser(
        prog="span",
        description="Align a math paper (LaTeX) with its Lean formalization.",
    )
    p.add_argument("-V", "--version", action="version", version=f"span {__version__}")
    p.add_argument("--vocabulary", action="store_true", help="print the controlled vocabulary and exit")
    sub = p.add_subparsers(dest="cmd", metavar="<command>")

    def add(name, fn, configure=None):
        q = sub.add_parser(name, help=(fn.__doc__ or "").strip().split("\n")[0])
        _common(q)
        if configure:
            configure(q)
        q.set_defaults(func=fn)
        return q

    add("build", cmd_build, lambda q: (
        q.add_argument("--no-spines", action="store_true", help="write only the .lea ledger"),
        q.add_argument("--decls", action="store_true", help="also check named lean decls exist in source with matching kind (C13)"),
        q.add_argument("--latex", action="store_true", help="also run the pdflatex compile check (C8)"),
    ))
    add("check", cmd_check, lambda q: (
        q.add_argument("--decls", action="store_true", help="check named lean decls exist in source with matching kind (C13)"),
        q.add_argument("--latex", action="store_true", help="include the pdflatex compile check (C8)"),
        q.add_argument("--strict", action="store_true", help="treat warnings as failures"),
    ))
    add("compare", cmd_compare, lambda q: q.add_argument("--against", help="an existing .lea to diff against"))
    add("stats", cmd_stats, lambda q: q.add_argument("--json", action="store_true", help="emit JSON"))
    add("graph", cmd_graph, lambda q: (
        q.add_argument("--dot", help="write DOT to this file instead of stdout"),
        q.add_argument("--render", action="store_true", help="with --paper-facing, typeset paper statements with LaTeX images (needs a TeX install)"),
        q.add_argument("--paper-facing", action="store_true", help="one node per paper object (collapse Lean decls), edges projected onto paper objects -- the figure for the paper"),
        q.add_argument("--no-numbers", action="store_true", help="with --paper-facing, omit the reading-order numbers"),
        q.add_argument("--edge-source", choices=["auto", "native", "lean"], default="auto", help="graph edge source: native paper+Lean+ledger derivation for --paper-facing, or Lean elaborator dependencies for Lean-facing graphs"),
        q.add_argument("--edge-provenance", help="with --paper-facing --edge-source native, write a JSON audit explaining raw and displayed edges"),
        q.add_argument("--edge-reduction", choices=["auto", "none", "transitive"], default="auto", help="reduce displayed edges; auto uses transitive reduction"),
        q.add_argument("--lean-filter", choices=["all", "ledger"], default="all", help="with --edge-source lean and no --paper-facing, graph all Lean declarations or only ledger-owned declarations"),
        q.add_argument("--lean-module", help="with --edge-source lean, import only this Lean module instead of auto-detecting roots"),
    ))
    add("order", cmd_order, lambda q: (
        q.add_argument("--lean-module", help="import only this Lean module instead of auto-detecting roots"),
    ))
    add("vocabulary", cmd_vocabulary, lambda q: (
        q.add_argument("--json", action="store_true", help="emit JSON"),
    ))
    add("lean", cmd_lean)
    add("paper", cmd_paper)
    add("init-ledger", cmd_init_ledger, lambda q: (
        q.add_argument("--force", action="store_true", help="overwrite an existing ledger"),
    ))
    return p


def main(argv=None):
    p = build_parser()
    args = p.parse_args(argv)
    if getattr(args, "vocabulary", False):
        return cmd_vocabulary(args)
    if not getattr(args, "cmd", None):
        p.print_help()
        return 0
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
