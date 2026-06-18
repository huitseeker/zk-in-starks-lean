"""Optionally typeset LaTeX statement snippets to images, for use as Graphviz
node labels.  Requires a LaTeX install: latex+dvipng (preferred; ships with TeX
Live and yields transparent PNGs) or pdflatex+pdftoppm/pdftocairo.
"""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile


def _has(cmd) -> bool:
    return shutil.which(cmd) is not None


def has_renderer() -> bool:
    return (_has("latex") and _has("dvipng")) or (
        _has("pdflatex") and (_has("pdftoppm") or _has("pdftocairo"))
    )


# Packages from the paper preamble we should NOT pull into the standalone
# snippet (irrelevant or problematic for a tiny crop).
_SKIP_PKG = ("geometry", "hyperref", "tikz", "pgf", "{lea}", "inputenc",
             "fontenc", "lmodern")
_KEEP_PREFIX = ("\\newcommand", "\\renewcommand", "\\providecommand",
                "\\DeclareMathOperator", "\\definecolor", "\\newif")
_AUX_LABEL_RE = re.compile(r"^\\newlabel\{[^}]+\}\{")


def _balanced_braces(s: str) -> bool:
    depth = 0
    escaped = False
    for ch in s:
        if escaped:
            escaped = False
            continue
        if ch == "\\":
            escaped = True
        elif ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def build_preamble(paper_path) -> str:
    """Collect \\usepackage and macro definitions from the paper preamble so
    snippets render with the paper's custom commands (\\rin, \\Adem, ...).

    If the paper has a LaTeX aux file next to it, also import its label table so
    standalone snippets resolve \\ref and \\eqref to the paper's numbering.
    """
    try:
        text = open(paper_path, encoding="utf-8").read()
    except OSError:
        return ""
    pre = text.split(r"\begin{document}")[0]
    keep = []
    for ln in pre.splitlines():
        s = ln.strip()
        if s.startswith("\\usepackage"):
            if not any(p in s for p in _SKIP_PKG):
                keep.append(ln)
        elif s in ("\\notestrue", "\\notesfalse"):
            keep.append(ln)
        elif s.startswith(_KEEP_PREFIX) and _balanced_braces(s):
            keep.append(ln)
    label_defs = _aux_label_preamble(paper_path)
    if label_defs:
        keep.append(label_defs)
    return "\n".join(keep)


def _aux_label_preamble(paper_path: str) -> str:
    aux_path = os.path.splitext(paper_path)[0] + ".aux"
    try:
        lines = open(aux_path, encoding="utf-8", errors="ignore").read().splitlines()
    except OSError:
        return ""
    labels = []
    for ln in lines:
        s = ln.strip()
        if _AUX_LABEL_RE.match(s) and _balanced_braces(s):
            labels.append(s)
    if not labels:
        return ""
    return "\n".join(["\\makeatletter", *labels, "\\makeatother"])


def _run(cmd, cwd) -> None:
    try:
        subprocess.run(cmd, cwd=cwd, stdout=subprocess.DEVNULL,
                       stderr=subprocess.DEVNULL, timeout=60)
    except Exception:
        pass


def render_statement(body: str, preamble: str, outdir: str, varwidth: int = 250):
    """Typeset `body` (a LaTeX snippet) to a transparent PNG in outdir; return
    the absolute path, or None if rendering fails.  Cached by content hash.

    `varwidth` (pt) caps the line width: a smaller value wraps statements into
    narrow, tall nodes (used by the paper-facing graph to keep its layout)."""
    doc = (
        f"\\documentclass[border=2pt,varwidth={varwidth}pt]{{standalone}}\n"
        "\\usepackage{amsmath,amssymb}\n"
        f"{preamble}\n"
        "\\begin{document}\n\\small\n"
        f"{body}\n"
        "\\end{document}\n"
    )
    os.makedirs(outdir, exist_ok=True)
    h = hashlib.md5(doc.encode("utf-8")).hexdigest()[:12]
    png = os.path.abspath(os.path.join(outdir, f"stmt_{h}.png"))
    if os.path.exists(png):
        return png
    with tempfile.TemporaryDirectory() as td:
        with open(os.path.join(td, "s.tex"), "w", encoding="utf-8") as fh:
            fh.write(doc)
        if _has("latex") and _has("dvipng"):
            _run(["latex", "-interaction=nonstopmode", "-halt-on-error", "s.tex"], td)
            _run(["dvipng", "-D", "150", "-T", "tight", "-bg", "Transparent",
                  "-o", "s.png", "s.dvi"], td)
            if os.path.exists(os.path.join(td, "s.png")):
                shutil.copy(os.path.join(td, "s.png"), png)
                return png
        if _has("pdflatex"):
            _run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "s.tex"], td)
            if os.path.exists(os.path.join(td, "s.pdf")):
                if _has("pdftocairo"):
                    _run(["pdftocairo", "-png", "-transp", "-r", "150",
                          "-singlefile", "s.pdf", "s"], td)
                elif _has("pdftoppm"):
                    _run(["pdftoppm", "-png", "-r", "150", "-singlefile", "s.pdf", "s"], td)
                if os.path.exists(os.path.join(td, "s.png")):
                    shutil.copy(os.path.join(td, "s.png"), png)
                    return png
    return None
