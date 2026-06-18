"""Parse LaTeX labels from the paper into the paper spine.

Standard ``\\label{...}`` commands are the primary paper object identifiers.
Labels in theorem-like environments produce rich objects with statement text;
inline labels with recognized prefixes produce lightweight paper objects.  A
curated ledger supplies any nontrivial paper-to-Lean alignment.
"""
from __future__ import annotations

import re
from typing import List

from .model import PaperObject

SECTION_RE = re.compile(r"\\section\*?\{([^}]*)\}")
LABEL_RE = re.compile(r"\\label\{([^}]*)\}")
DISPLAY_ENV_RE = re.compile(
    r"\\begin\{(?P<env>equation\*?|align\*?|multline\*?)\}"
    r"(?P<body>.*?)\\end\{(?P=env)\}",
    re.DOTALL,
)
DISPLAY_BRACKET_RE = re.compile(r"\\\[(?P<body>.*?)\\\]", re.DOTALL)

PAPER_KINDS = {
    "definition", "lemma", "theorem", "proposition", "corollary", "remark",
    "example", "notation", "convention", "assumption", "axiom", "claim",
    "conjecture",
}
DEFAULT_ENV_KINDS = {kind: kind for kind in PAPER_KINDS}
NEWTHEOREM_RE = re.compile(
    r"\\newtheorem\*?\{(?P<env>[^}]*)\}"
    r"(?:\[[^\]]*\])?"
    r"\s*\{(?P<title>[^}]*)\}"
    r"(?:\[[^\]]*\])?"
)
KIND_PREFIX = {
    "def": "definition",
    "definition": "definition",
    "lem": "lemma",
    "lemma": "lemma",
    "thm": "theorem",
    "theorem": "theorem",
    "prop": "proposition",
    "proposition": "proposition",
    "cor": "corollary",
    "corollary": "corollary",
    "claim": "claim",
    "conj": "conjecture",
    "conjecture": "conjecture",
    "rem": "remark",
    "remark": "remark",
    "ex": "example",
    "example": "example",
    "not": "notation",
    "notation": "notation",
    "conv": "convention",
    "convention": "convention",
    "asm": "assumption",
    "assumption": "assumption",
    "ax": "axiom",
    "axiom": "axiom",
    "const": "constant",
    "constant": "constant",
    "prot": "definition",
    "protocol": "definition",
    "eq": "definition",
    "equation": "definition",
}


def _clean_stmt(body: str) -> str:
    body = re.sub(r"\\label\{[^}]*\}", "", body)
    body = re.sub(r"(?<!\\)%.*", "", body)
    return re.sub(r"\s+", " ", body).strip()


def _kind_from_label(label: str):
    prefix = label.split(":", 1)[0].strip()
    return KIND_PREFIX.get(prefix)


def _canonical_kind(name: str):
    key = re.sub(r"[^a-z]", "", name.lower())
    if key == "protocol":
        return "definition"
    return KIND_PREFIX.get(key) or (key if key in PAPER_KINDS else None)


def _env_kind_map(text: str) -> dict:
    envs = dict(DEFAULT_ENV_KINDS)
    for m in NEWTHEOREM_RE.finditer(text):
        env = m.group("env").strip()
        kind = _canonical_kind(m.group("title").strip())
        if env and kind:
            envs[env] = kind
    return envs


def _stmt_env_re(envs):
    names = sorted((re.escape(env) for env in envs), key=len, reverse=True)
    return re.compile(
        r"\\begin\{(" + "|".join(names) + r")\}"
        r"(?:\[((?:[^\[\]]|\[[^\]]*\])*)\])?\s*\\label\{([^}]*)\}"
        r"(.*?)\\end\{\1\}",
        re.DOTALL,
    )


def parse_paper(path: str, source: str = None) -> List[PaperObject]:
    text = open(path, encoding="utf-8").read()
    sections = [(m.start(), m.group(1)) for m in SECTION_RE.finditer(text)]
    env_kinds = _env_kind_map(text)
    stmt_env_re = _stmt_env_re(env_kinds)

    def section_at(pos: int):
        cur = None
        for p, name in sections:
            if p <= pos:
                cur = name
            else:
                break
        return cur

    stmt_envs = [
        (m.start(), m.end(), m.group(1), m.group(2), m.group(3), m.group(4))
        for m in stmt_env_re.finditer(text)
    ]

    by_id = {}
    positions = {}
    consumed_labels = set()
    for start, _end, env, ti, lab, body in stmt_envs:
        kind = env_kinds[env]
        line = text.count("\n", 0, start) + 1
        obj = PaperObject(
            id=lab,
            kind=kind,
            line=line,
            section=section_at(start),
            env=env,
            label=lab,
            title=ti.strip() if ti else None,
            statement=_clean_stmt(body),
            source=source,
        )
        by_id[lab] = obj
        positions[lab] = start
        consumed_labels.add(lab)

    display_matches = [
        (m.start(), m.group("env"), m.group("body"))
        for m in DISPLAY_ENV_RE.finditer(text)
    ] + [
        (m.start(), "displaymath", m.group("body"))
        for m in DISPLAY_BRACKET_RE.finditer(text)
    ]
    for start, env, body in display_matches:
        labels = [lab.strip() for lab in LABEL_RE.findall(body)]
        eq_labels = [
            lab for lab in labels
            if lab.startswith("eq:") or lab.startswith("equation:")
        ]
        if not eq_labels:
            continue
        statement = _clean_stmt(body)
        for lab in eq_labels:
            if lab in by_id:
                continue
            line = text.count("\n", 0, start) + 1
            by_id[lab] = PaperObject(
                id=lab,
                kind="definition",
                line=line,
                section=section_at(start),
                env=env,
                label=lab,
                title=None,
                statement=statement,
                source=source,
            )
            positions[lab] = start
            consumed_labels.add(lab)

    for m in LABEL_RE.finditer(text):
        lab = m.group(1).strip()
        if lab in consumed_labels or lab in by_id:
            continue
        kind = _kind_from_label(lab)
        if not kind:
            continue
        line = text.count("\n", 0, m.start()) + 1
        by_id[lab] = PaperObject(
            id=lab,
            kind=kind,
            line=line,
            section=section_at(m.start()),
            env=None,
            label=lab,
            title=None,
            statement=None,
            source=source,
        )
        positions[lab] = m.start()

    return [by_id[k] for k, _ in sorted(positions.items(), key=lambda kv: kv[1])]


def parse_papers(paths: List[str], sources: List[str] = None) -> List[PaperObject]:
    """Parse multiple labeled paper roots into one source-aware paper spine."""
    out: List[PaperObject] = []
    sources = sources or [None] * len(paths)
    for path, source in zip(paths, sources):
        out.extend(parse_paper(path, source=source))
    return out
