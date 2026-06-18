"""Parse raw Lean source into the Lean-side object spine."""
from __future__ import annotations

import re
import os
from typing import List

from .model import LeanNode, Status

# Direct-Lean annotation support.  These annotations are inert Lean comments,
# so they do not require a custom Lean attribute or any imported span module:
#
#   -- span: id=thm:one kind=theorem title="One equals one"
#   theorem one_eq_one ...
#
# or inside the doc-comment immediately preceding the declaration:
#
#   /-- span:
#       id=thm:one
#       kind=theorem
#       title=One equals one
#       statement=The distinguished object equals itself.
#   -/
#   theorem weight_move_le_of_dist ...
_DEF_KW = ("def", "abbrev", "instance", "structure", "inductive", "class",
           "opaque", "axiom")
_THM_KW = ("theorem", "lemma")
_KW = "|".join(_DEF_KW + _THM_KW)
_MOD = r"(?:noncomputable|partial|unsafe|protected|private|scoped|local|nonrec)\s+"
LEAN_DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:" + _MOD + r")*"
    r"(?P<kw>" + _KW + r")\s+"
    r"(?P<name>«[^»]+»|[A-Za-z_][\w'.]*)"
)
NS_RE = re.compile(r"^namespace\s+([\w.]+)")
END_RE = re.compile(r"^end(?:\s+([\w.]+))?\s*$")
LEAN_SECTION_RE = re.compile(r"^section\b(?:\s+([\w.]+))?")
SPAN_LINE_RE = re.compile(r"^\s*--\s*span:\s*(.*)$")
SPAN_BLOCK_RE = re.compile(r"/--(?P<body>.*?)span:\s*(?P<meta>.*?)-/", re.DOTALL)
KEY_RE = re.compile(
    r"(?P<key>[A-Za-z_][\w-]*)\s*=\s*"
    r"(?P<val>\{[^}]*\}|\"[^\"]*\"|'[^']*'|.*?)(?=\s+[A-Za-z_][\w-]*\s*=|$)",
    re.DOTALL,
)
NO_PROOF_KINDS = {"definition", "remark", "example", "notation", "convention",
                  "assumption", "axiom", "constant"}


def _strip_lean_comments(line: str, depth: int):
    """Remove Lean block and line comments, carrying block-comment depth."""
    out, i = [], 0
    while i < len(line):
        two = line[i:i + 2]
        if depth > 0:
            if two == "-/":
                depth -= 1
                i += 2
            elif two == "/-":
                depth += 1
                i += 2
            else:
                i += 1
            continue
        if two == "/-":
            depth += 1
            i += 2
        elif two == "--":
            break
        else:
            out.append(line[i])
            i += 1
    return "".join(out), depth


def _parse_span_meta(text: str) -> dict:
    """Parse span key-value metadata from Lean comments."""
    meta = {}
    cleaned = []
    for raw in text.splitlines():
        line = raw.strip()
        line = re.sub(r"^[-*/\s]+", "", line).strip()
        if line:
            cleaned.append(line)
    body = " ".join(cleaned)
    if body.startswith("span:"):
        body = body[len("span:"):].strip()
    for m in KEY_RE.finditer(body):
        key = m.group("key").strip().replace("-", "_")
        val = m.group("val").strip().rstrip(",")
        if val.startswith("{") and val.endswith("}"):
            val = val[1:-1].strip()
        if (val.startswith('"') and val.endswith('"')) or (val.startswith("'") and val.endswith("'")):
            val = val[1:-1]
        meta[key] = val
    return meta


def _pending_span_meta(text_before_decl: str):
    """Return the closest span annotation immediately before a declaration."""
    tail = text_before_decl[-4000:]
    line_meta = None
    for line in tail.splitlines():
        m = SPAN_LINE_RE.match(line)
        if m:
            line_meta = _parse_span_meta(m.group(1))
        elif line.strip() and not line.strip().startswith("--") and line_meta is not None:
            line_meta = None
    block_meta = None
    for m in SPAN_BLOCK_RE.finditer(tail):
        block_meta = _parse_span_meta(m.group("meta"))
    return line_meta or block_meta


def _kind_from_kw(kw: str) -> str:
    return "lemma" if kw in _THM_KW else "definition"


def _decl_statement(block: str) -> str:
    block = re.sub(r"\s+", " ", block).strip()
    for marker in (" := ", " by "):
        if marker in block:
            block = block.split(marker, 1)[0].strip()
    return block


def _decl_has_sorry(block: str) -> bool:
    return bool(re.search(r"\b(sorry|admit)\b", block))


def _lean_files(paths: List[str]) -> List[str]:
    files = []
    for path in paths:
        if os.path.isdir(path):
            for root, dirs, names in os.walk(path):
                if ".lake" in root.split(os.sep):
                    dirs[:] = []
                    continue
                for name in names:
                    if name.startswith("span_deps_"):
                        continue
                    if name.endswith(".lean"):
                        files.append(os.path.join(root, name))
        elif path.endswith(".lean") and not os.path.basename(path).startswith("span_deps_"):
            files.append(path)
    return sorted(files)


def parse_lean_source(path: str, source: str = None) -> List[LeanNode]:
    """Parse declarations from a Lean source file.

    Every declaration becomes a Lean spine node keyed by its fully-qualified
    declaration name.  Optional inert ``span:`` comments immediately before a
    declaration can override the paper-facing id/kind/title/statement metadata.
    """
    text = open(path, encoding="utf-8").read()
    lines = text.splitlines(keepends=True)
    stack: List[str] = []
    depth = 0
    section = None
    positions = []
    offset = 0
    for raw in lines:
        line, depth = _strip_lean_comments(raw, depth)
        stripped = line.strip()
        if stripped:
            m = NS_RE.match(stripped)
            if m:
                stack.append("ns:" + m.group(1))
            elif LEAN_SECTION_RE.match(stripped):
                nm = LEAN_SECTION_RE.match(stripped).group(1)
                section = nm or section
                stack.append("sec:" + nm if nm else "sec")
            elif END_RE.match(stripped):
                if stack:
                    stack.pop()
            m = LEAN_DECL_RE.match(stripped)
            if m:
                prefix = ".".join(e[3:] for e in stack if e.startswith("ns:"))
                name = m.group("name")
                fqn = f"{prefix}.{name}" if prefix else name
                positions.append((offset + raw.find(stripped), m.group("kw"), fqn, section))
        offset += len(raw)

    nodes: List[LeanNode] = []
    for i, (pos, kw, fqn, sec) in enumerate(positions):
        meta = _pending_span_meta(text[:pos])
        end = positions[i + 1][0] if i + 1 < len(positions) else len(text)
        block = text[pos:end]
        meta = meta or {}
        kind = meta.get("kind") or _kind_from_kw(kw)
        nid = meta.get("id") or fqn
        title = meta.get("title") or nid
        statement = meta.get("statement") or _decl_statement(block)
        no_proof = kind in NO_PROOF_KINDS
        ok = not _decl_has_sorry(block)
        nodes.append(LeanNode(
            id=nid,
            kind=kind,
            title=title,
            statement=statement,
            proof=None,
            decls=[fqn],
            status=Status(True, None if no_proof else ok),
            section=sec,
            source=source,
        ))
    return nodes


def parse_lean_sources(paths: List[str], sources: List[str] = None) -> List[LeanNode]:
    """Parse declarations from one or more Lean files/directories."""
    files = _lean_files(paths)
    source_map = {}
    if sources:
        for path, src in zip(paths, sources):
            if os.path.isdir(path):
                for f in _lean_files([path]):
                    source_map[f] = os.path.join(src, os.path.relpath(f, path))
            else:
                source_map[path] = src
    out: List[LeanNode] = []
    for path in files:
        out.extend(parse_lean_source(path, source=source_map.get(path)))
    return out
