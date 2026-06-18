"""Lean elaborator dependency extraction for graph construction.

For each selected declaration, span runs Lean and BFS-traverses the constants
referenced by the declaration's type and, for definitions, its body.  The walk
recurses through project-internal helper declarations but stops at other
selected declarations.  This yields the direct statement/formal dependencies
used by native paper-facing and Lean-facing graphs.

Scope note: imported Lean theorem proof terms are not retained in oleans
(``ConstantInfo.value?`` is ``none`` for imported theorems), so proof-only
theorem dependencies are not recovered here.  Paper-facing proof edges are
instead derived from explicit LaTeX references.
"""
from __future__ import annotations

import glob
import os
import subprocess
from typing import Dict, List, Optional, Set, Tuple

from .model import Finding


class LeanUnavailable(RuntimeError):
    """Raised when Lean cannot be run or the project is not built."""


def _modules(lean_dir: str, module: Optional[str]) -> List[str]:
    if module:
        return [module]
    # Library roots are the top-level *.lean files (excluding lakefile.lean).
    roots = [
        os.path.splitext(os.path.basename(p))[0]
        for p in glob.glob(os.path.join(lean_dir, "*.lean"))
        if os.path.basename(p) != "lakefile.lean"
    ]
    return sorted(roots)


def _script(modules: List[str], decls: List[str], pkg: str) -> str:
    """A Lean script that, for each target decl, BFS-traverses the constants it
    references -- recursing THROUGH project-internal (``pkg.*``) helper decls but
    STOPPING at other target (spine-owned) decls -- and prints the set of
    target decls thus reached.  That yields each node's true direct dependency on
    other spine nodes, looking past private helpers the spine never names.
    """
    imports = "\n".join(f"import {m}" for m in modules)
    # Lean Name literals are a single leading backtick + dotted identifier.
    names = ", ".join(f"`{d}" for d in decls)
    return (
        imports + "\n"
        "open Lean\n"
        f"private def spanTargets : List Name := [{names}]\n"
        f"private def spanPkg : Name := `{pkg}\n"
        "private def constsOf (env : Environment) (n : Name) : Array Name :=\n"
        "  match env.find? n with\n"
        "  | none => #[]\n"
        "  | some ci => ci.type.getUsedConstants ++ ((ci.value?.map (·.getUsedConstants)).getD #[])\n"
        "private partial def spanReach (env : Environment) (b : NameSet) (start : Name)\n"
        "    (frontier : List Name) (visited found : NameSet) : NameSet :=\n"
        "  match frontier with\n"
        "  | [] => found\n"
        "  | c :: rest =>\n"
        "    if c == start then spanReach env b start rest visited found\n"
        "    else if b.contains c then spanReach env b start rest visited (found.insert c)\n"
        "    else if spanPkg.isPrefixOf c && !visited.contains c then\n"
        "      spanReach env b start ((constsOf env c).toList ++ rest) (visited.insert c) found\n"
        "    else spanReach env b start rest visited found\n"
        "#eval show MetaM Unit from do\n"
        "  let env ← getEnv\n"
        "  let b : NameSet := spanTargets.foldl (·.insert ·) NameSet.empty\n"
        "  for n in spanTargets do\n"
        "    match env.find? n with\n"
        "    | none => IO.println s!\"{n}|<MISSING>\"\n"
        "    | some _ =>\n"
        "      let r := (spanReach env b n (constsOf env n).toList NameSet.empty NameSet.empty).toList\n"
        "      let s := String.intercalate \" \" (r.map toString)\n"
        "      IO.println s!\"{n}|{s}\"\n"
    )


def extract_lean_deps(lean_dir: str, decls: List[str], module: Optional[str] = None,
                      pkg: Optional[str] = None, timeout: int = 600) -> Dict[str, dict]:
    """Run Lean over `lean_dir` and return, per decl name,
    ``{decl: {"exists": bool, "deps": set}}`` where ``deps`` is the set of other
    target decls it reaches (through project-internal helpers).  Raises
    LeanUnavailable if Lean can't run / the import fails (project not built)."""
    if not lean_dir or not os.path.isdir(lean_dir):
        raise LeanUnavailable(f"lean dir not found ({lean_dir})")
    modules = _modules(lean_dir, module)
    if not modules:
        raise LeanUnavailable(f"no library root module found under {lean_dir}")
    src = _script(modules, decls, pkg or _pkg_prefix(decls))
    decl_set = set(decls)

    import tempfile
    with tempfile.NamedTemporaryFile("w", suffix=".lean", prefix="span_deps_",
                                     delete=False) as fh:
        fh.write(src)
        script = fh.name
    try:
        try:
            proc = subprocess.run(
                ["lake", "env", "lean", script],
                cwd=lean_dir, capture_output=True, text=True, timeout=timeout,
            )
        except FileNotFoundError as e:
            raise LeanUnavailable("`lake` not found on PATH; install the Lean toolchain") from e
        except subprocess.TimeoutExpired as e:
            raise LeanUnavailable(f"lake env lean timed out after {timeout}s") from e
    finally:
        try:
            os.unlink(script)
        except OSError:
            pass

    out: Dict[str, dict] = {}
    for line in proc.stdout.splitlines():
        if "|" not in line:
            continue
        name, _, rest = line.partition("|")
        if name not in decl_set:
            continue
        if rest == "<MISSING>":
            out[name] = {"exists": False, "deps": set()}
        else:
            out[name] = {"exists": True, "deps": set(rest.split())}
    if not out:
        tail = (proc.stderr or proc.stdout or "").strip().splitlines()[-8:]
        raise LeanUnavailable(
            "Lean produced no dependency output (project not built or import failed):\n  "
            + "\n  ".join(tail)
        )
    return out


def _pkg_prefix(decls) -> str:
    """The common leading namespace component of the decl names, used to scope
    the in-Lean BFS to project-internal declarations."""
    firsts = {d.split(".", 1)[0] for d in decls if d}
    return firsts.pop() if len(firsts) == 1 else "SpanProject"


def derive_paper_edges_from_lean_with_provenance(
        entries, lean_dir, module: Optional[str] = None, timeout: int = 600
) -> Tuple[Set[Tuple[str, str]], List[Finding], Dict[Tuple[str, str], List[dict]]]:
    """Derive paper-facing dependency edges from the actual Lean declarations
    named by a ledger.

    The ledger maps paper ids to Lean declarations.  We ask Lean for the
    declaration-level dependencies among exactly those declarations, then project
    each dependency back to the owning paper ids:

      source decl owned by P depends on target decl owned by Q  ==>  Q -> P

    The returned edges are statement/formal dependencies.  Proof-only theorem
    dependencies are not emitted here because imported Lean oleans do not retain
    theorem proof terms.

    The provenance map records the concrete Lean declaration dependency or
    dependencies that project to each paper-facing edge.
    """
    decl_owners: Dict[str, Set[str]] = {}
    owner_decls: Dict[str, Set[str]] = {}
    for e in entries or []:
        if e.span_status == "paper_half":
            continue
        if e.paper_ids:
            owner = e.paper_ids[0]
        elif e.span_status == "lean_half":
            owner = e.id
        else:
            continue
        for d in e.lean_decls:
            decl_owners.setdefault(d, set()).add(owner)
            owner_decls.setdefault(owner, set()).add(d)

    if not decl_owners:
        return (
            set(),
            [Finding("G1", "info", "no ledger-owned Lean declarations; no Lean edges derived")],
            {},
        )

    try:
        data = extract_lean_deps(lean_dir, sorted(decl_owners), module,
                                 _pkg_prefix(decl_owners), timeout)
    except LeanUnavailable as e:
        return (
            set(),
            [Finding("G1", "error", f"Lean edge derivation could not run: {e}")],
            {},
        )

    findings: List[Finding] = []
    for d, owners in sorted(decl_owners.items()):
        if not data.get(d, {}).get("exists", False):
            where = ",".join(sorted(owners))
            findings.append(Finding(
                "G1", "error",
                f"lean decl '{d}' not found in the built environment while deriving graph edges",
                where,
            ))

    edges: Set[Tuple[str, str]] = set()
    provenance: Dict[Tuple[str, str], List[dict]] = {}
    for owner, decls in sorted(owner_decls.items()):
        for d in sorted(decls):
            info = data.get(d)
            if not info or not info.get("exists", False):
                continue
            for dep in sorted(info["deps"]):
                for dep_owner in sorted(decl_owners.get(dep, set())):
                    if dep_owner != owner:
                        edge = (dep_owner, owner)
                        edges.add(edge)
                        provenance.setdefault(edge, []).append({
                            "source": "lean",
                            "rule": "declaration_dependency",
                            "dependency_owner": dep_owner,
                            "dependent_owner": owner,
                            "dependency_decl": dep,
                            "dependent_decl": d,
                        })

    if not any(f.severity == "error" for f in findings):
        findings.append(Finding(
            "G1", "info",
            f"derived {len(edges)} paper-facing edge(s) from Lean dependencies over {len(decl_owners)} ledger declaration(s)",
        ))
    return edges, findings, provenance


def derive_paper_edges_from_lean(entries, lean_dir, module: Optional[str] = None,
                                 timeout: int = 600) -> Tuple[Set[Tuple[str, str]], List[Finding]]:
    edges, findings, _provenance = derive_paper_edges_from_lean_with_provenance(
        entries, lean_dir, module=module, timeout=timeout,
    )
    return edges, findings


def derive_lean_edges_from_lean_nodes(lean_nodes, lean_dir, module: Optional[str] = None,
                                      timeout: int = 600) -> Tuple[Set[Tuple[str, str]], List[Finding]]:
    """Derive Lean-facing dependency edges among the given Lean spine nodes.

    Edges are returned as Lean-node ids ``Q -> P`` when a declaration owned by
    ``P`` depends on a declaration owned by ``Q``.  Dependencies are type/body
    constants reached through project-internal helper declarations, stopping at
    the selected target declarations.
    """
    decl_owner: Dict[str, str] = {}
    for n in lean_nodes or []:
        if not getattr(n, "id", None):
            continue
        for d in getattr(n, "decls", []) or []:
            decl_owner.setdefault(d, n.id)
    if not decl_owner:
        return set(), [Finding("G1", "info", "no Lean declarations selected; no Lean edges derived")]

    try:
        data = extract_lean_deps(lean_dir, sorted(decl_owner), module,
                                 _pkg_prefix(decl_owner), timeout)
    except LeanUnavailable as e:
        return set(), [Finding("G1", "error", f"Lean edge derivation could not run: {e}")]

    findings: List[Finding] = []
    for d, owner in sorted(decl_owner.items()):
        if not data.get(d, {}).get("exists", False):
            findings.append(Finding(
                "G1", "error",
                f"lean decl '{d}' not found in the built environment while deriving graph edges",
                owner,
            ))

    edges: Set[Tuple[str, str]] = set()
    for d, owner in sorted(decl_owner.items()):
        info = data.get(d)
        if not info or not info.get("exists", False):
            continue
        for dep in sorted(info["deps"]):
            dep_owner = decl_owner.get(dep)
            if dep_owner and dep_owner != owner:
                edges.add((dep_owner, owner))

    if not any(f.severity == "error" for f in findings):
        findings.append(Finding(
            "G1", "info",
            f"derived {len(edges)} Lean-facing edge(s) from Lean dependencies over {len(decl_owner)} declaration(s)",
        ))
    return edges, findings


def transitive_reduce_edges(edges: Set[Tuple[str, str]]) -> Set[Tuple[str, str]]:
    """Return a simple transitive reduction of a directed edge set.

    For each edge ``u -> v``, remove it when there is another path from ``u`` to
    ``v``.  This is used as a display reduction for paper-facing graphs: the Lean
    extractor may report many foundational edges, while the reduced graph keeps
    the structural cover relations visible.
    """
    edges = set(edges)
    by_src: Dict[str, Set[str]] = {}
    for u, v in edges:
        by_src.setdefault(u, set()).add(v)

    def has_alternative_path(src: str, dst: str, skip: Tuple[str, str]) -> bool:
        seen = {src}
        stack = [w for w in by_src.get(src, set()) if (src, w) != skip]
        while stack:
            cur = stack.pop()
            if cur == dst:
                return True
            if cur in seen:
                continue
            seen.add(cur)
            stack.extend(by_src.get(cur, set()))
        return False

    return {
        edge for edge in edges
        if not has_alternative_path(edge[0], edge[1], edge)
    }
