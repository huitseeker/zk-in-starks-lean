#!/usr/bin/env python3
"""Regenerate span artifacts and the Verso paper/Lean crosswalk chapter."""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "span" / "main.lea"
OUT = ROOT / "build" / "span"
RENDERED = OUT / "rendered"
LITERATE = ROOT / "ZkStarksCompare" / "Literate.lean"
LEAN_NAME_RE = re.compile(r"(?<![\w'])ZkStarks(?:\.[\w']+)+")
CONTEXT_LIMIT = 4
COVERAGE_STATUSES = {"checked", "documented", "gap", "excluded"}
LABEL_RE = re.compile(r"\\label\{([^}]+)\}")
DISPLAY_ENV_RE = re.compile(
    r"\\begin\{(equation\*?|align\*?|multline\*?|gather\*?)\}"
)
SECTION_RE = re.compile(r"\\(?:sub)*section\*?\{([^}]*)\}")
CONTEXT_PRIORITY = {
    name: idx
    for idx, name in enumerate(
        [
            "ZkStarks.QuerySet'",
            "ZkStarks.Prob.PolynomialsDegreeLt",
            "ZkStarks.Prob.EvaluationSpace",
            "ZkStarks.Prob.EvaluationRange",
            "ZkStarks.Prob.EvaluationsUniform",
            "ZkStarks.Prob.EvaluationsIndependent",
            "ZkStarks.vanishingPoly",
            "ZkStarks.evalMap",
            "ZkStarks.ExtensionMaskPolynomialSource",
            "ZkStarks.Protocol2BatchDifferenceCertificate",
            "ZkStarks.paperMaskBatchTranscriptProbabilityMeasure",
            "ZkStarks.AIRConstraintSystem",
            "ZkStarks.AIRChallenges",
            "ZkStarks.AIRProtocolField",
            "ZkStarks.AIRPaperFieldSetup",
            "ZkStarks.AIRPaperQuerySetSetup",
            "ZkStarks.Residue.Domain",
            "ZkStarks.Residue.Queries",
            "ZkStarks.Residue.decode",
            "ZkStarks.airDeepFullQueryDomain",
            "ZkStarks.airFRIFullQueryDomain",
            "ZkStarks.airLayerTwoMaskingBudget",
            "ZkStarks.JointEvaluationSpace",
            "ZkStarks.LagrangeCosetGeometry",
            "ZkStarks.LagrangeIdeal.Source",
            "ZkStarks.LagrangeIdeal.FullQueryView",
            "ZkStarks.lagrangeAIRTotal",
            "ZkStarks.lagrangePolynomialJointLaw",
        ]
    )
}


def paper_tex() -> Path:
    configured = os.environ.get("PAPER_TEX")
    if configured:
        path = Path(configured).expanduser()
        return path if path.is_absolute() else ROOT / path

    return ROOT / "paper" / "v2" / "main.tex"


PAPER = paper_tex()


def strip_latex_comments(text: str) -> str:
    """Remove comments while preserving line breaks and escaped percent signs."""
    return "\n".join(re.sub(r"(?<!\\)%.*", "", line) for line in text.splitlines())


def braced_argument(text: str, start: int) -> tuple[str, int]:
    """Read a balanced TeX argument, including nested command arguments."""
    while start < len(text) and text[start].isspace():
        start += 1
    if start == len(text) or text[start] != "{":
        raise ValueError(f"expected braced argument near {text[start:start + 40]!r}")
    depth = 1
    pos = start + 1
    while pos < len(text):
        if text[pos] == "\\" and pos + 1 < len(text) and text[pos + 1] in "{}":
            pos += 2
            continue
        if text[pos] == "{":
            depth += 1
        elif text[pos] == "}":
            depth -= 1
            if depth == 0:
                return text[start + 1:pos], pos + 1
        pos += 1
    raise ValueError("unclosed TeX argument")


def command_arguments(text: str, command: str):
    for match in re.finditer(r"\\" + command + r"\b", text):
        argument, end = braced_argument(text, match.end())
        yield match.start(), end, argument


def replace_command(text: str, command: str, render) -> str:
    for start, end, argument in reversed(list(command_arguments(text, command))):
        text = text[:start] + render(argument) + text[end:]
    return text


def alignment_rows(text: str) -> list[str]:
    """Split outer alignment rows, preserving nested braces/environments."""
    rows, start, depth, environments = [], 0, 0, 0
    pos = 0
    while pos < len(text):
        env = re.match(r"\\(begin|end)\{[^}]+\}", text[pos:])
        if env:
            environments += 1 if env.group(1) == "begin" else -1
            pos += env.end()
            continue
        if text.startswith(r"\\", pos) and depth == 0 and environments == 0:
            rows.append(text[start:pos])
            pos += 2
            start = pos
            continue
        if text[pos] == "\\" and pos + 1 < len(text) and text[pos + 1] in "{}":
            pos += 2
            continue
        if text[pos] == "{":
            depth += 1
        elif text[pos] == "}":
            depth -= 1
        pos += 1
    rows.append(text[start:])
    return rows


def paper_references(text: str) -> tuple[dict[str, str], dict[str, str]]:
    """Number the local paper's sections, statement counters, and equations."""
    references, groups = {}, {}
    section = 0
    subsection = 0
    appendix = False
    group = "Introduction"
    counters = dict(thm=0, lem=0, cor=0, table=0, protocol=0, equation=0)
    current = ""
    token = re.compile(
        r"\\appendix|\\(subsection|section)\{([^}]+)\}|"
        r"\\begin\{(thm|rem|defn|lem|cor|table|protocol|equation|align|multline|gather)(\*?)\}|"
        r"\\label\{([^}]+)\}|\\\\|\\end\{(equation|align|multline|gather)(\*?)\}|\\\["
    )
    display = None
    for match in token.finditer(text):
        if match.group(0) == r"\appendix":
            appendix, section = True, 0
        elif match.group(1):
            if match.group(1) == "section":
                section += 1
                subsection = 0
                group = ("Appendix A: " if appendix else "") + match.group(2)
            else:
                subsection += 1
            current = "A" if appendix else str(section)
            if subsection:
                current += f".{subsection}"
        elif match.group(3):
            env = match.group(3)
            if env in {"equation", "align", "multline", "gather"}:
                display = env if not match.group(4) else None
                if display:
                    counters["equation"] += 1
                    current = str(counters["equation"])
                else:
                    current = ""
            else:
                counter = "thm" if env in {"rem", "defn"} else env
                counters[counter] += 1
                current = str(counters[counter])
        elif match.group(5):
            label = match.group(5)
            references[label] = current
            groups[label] = group
        elif match.group(6):
            display = None
        elif match.group(0) == r"\[":
            current = ""
        elif display == "align":
            counters["equation"] += 1
            current = str(counters["equation"])
    return references, groups


REFERENCES: dict[str, str] = {}
GROUPS: dict[str, str] = {}
CITATIONS: dict[str, str] = {}


def citation_titles() -> dict[str, str]:
    bib = (PAPER.parent / "SNARKs.bib").read_text(encoding="utf-8")
    result = {}
    for entry in re.finditer(r"@\w+\{([^,]+),", bib):
        end = bib.find("\n@", entry.end())
        body = bib[entry.end():end if end >= 0 else len(bib)]
        title = re.search(r"\btitle\s*=\s*", body, re.I)
        if title:
            argument, _ = braced_argument(body, title.end())
            result[entry.group(1)] = argument.replace("{", "").replace("}", "")
    return result


def display_statement_for_label(text: str, label_match: re.Match[str]) -> str:
    """Extract the display or section title containing one live LaTeX label."""
    label_pos = label_match.start()
    for begin in reversed(list(DISPLAY_ENV_RE.finditer(text, 0, label_pos))):
        end_token = rf"\end{{{begin.group(1)}}}"
        end_pos = text.find(end_token, begin.end())
        if end_pos >= label_match.end():
            statement = text[begin.end():end_pos]
            if begin.group(1).startswith("align") and len(LABEL_RE.findall(statement)) > 1:
                statement = next(row for row in alignment_rows(statement)
                                 if label_match.group(0) in row)
            statement = LABEL_RE.sub("", statement)
            return "\\[\n" + statement.strip() + "\n\\]"

    # Span does not consistently recognize the manuscript's cor environment.
    cor = text.rfind(r"\begin{cor}", 0, label_pos)
    if cor >= 0 and text.find(r"\end{cor}", cor) > label_pos:
        return text[label_match.end():text.index(r"\end{cor}", label_pos)].strip()
    if label_match.group(1).startswith("tab:"):
        caption = text.rindex(r"\caption", 0, label_pos)
        return braced_argument(text, caption + len(r"\caption"))[0]

    sections = list(SECTION_RE.finditer(text, 0, label_pos))
    if sections:
        section = sections[-1]
        next_section = SECTION_RE.search(text, section.end())
        if next_section is None or label_pos < next_section.start():
            return section.group(1).strip()

    return ""


def paper_label_inventory() -> tuple[dict[str, int], dict[str, str]]:
    if not PAPER.exists():
        raise SystemExit(f"paper source not found: {PAPER}")
    for name, expected in (
        ("main.tex", "86ce850892adbc3b1c32ff45007083b1d8a4e872"),
        ("SNARKs.bib", "61d226b8b4b57e5b73afe2db51171a154a616ee9"),
    ):
        path = PAPER if name == "main.tex" else PAPER.parent / name
        actual = subprocess.check_output(["git", "hash-object", "--no-filters", path], text=True).strip()
        if actual != expected:
            raise SystemExit(f"expected V2 blob {expected} for {path}, got {actual}")
    text = strip_latex_comments(PAPER.read_text(encoding="utf-8"))
    REFERENCES.update(paper_references(text)[0])
    GROUPS.update(paper_references(text)[1])
    CITATIONS.update(citation_titles())
    matches = list(LABEL_RE.finditer(text))
    order: dict[str, int] = {}
    statements: dict[str, str] = {}
    for index, match in enumerate(matches):
        label = match.group(1)
        if label in order:
            raise SystemExit(f"duplicate live LaTeX label: {label}")
        order[label] = index
        statements[label] = display_statement_for_label(text, match)
    return order, statements


def span_exe() -> str:
    configured = os.environ.get("SPAN")
    if configured:
        return configured
    found = shutil.which("span")
    if found:
        return found
    raise SystemExit("span executable not found; set SPAN=/path/to/span")


def run(args: list[str], *, stdout: Path | None = None, check: bool = True) -> None:
    if stdout:
        stdout.parent.mkdir(parents=True, exist_ok=True)
        with stdout.open("w", encoding="utf-8") as out:
            subprocess.run(args, cwd=ROOT, check=check, stdout=out)
    else:
        subprocess.run(args, cwd=ROOT, check=check)


def run_capture(args: list[str], *, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        args,
        cwd=ROOT,
        check=check,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )


def span_args(command: str, *, lean_module: bool = False) -> list[str]:
    args = [
        "lake",
        "env",
        span_exe(),
        command,
        "--project",
        ".",
        "--paper",
        str(PAPER),
        "--lean-source",
        "ZkStarks",
        "--ledger",
        str(LEDGER),
    ]
    if lean_module:
        args.extend(["--lean-module", "ZkStarks"])
    return args


def dot_args(*args: str) -> list[str]:
    return [
        "lake",
        "env",
        "dot",
        *args,
    ]


def refresh_span_artifacts() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    run(span_args("compare"), stdout=OUT / "compare.txt")
    run(span_args("stats") + ["--json"], stdout=OUT / "stats.json")
    run(span_args("order", lean_module=True), stdout=OUT / "order.txt", check=False)
    run(span_args("paper"), stdout=OUT / "paper_spine.json")
    run(span_args("lean"), stdout=OUT / "lean_spine.json")

    RENDERED.mkdir(parents=True, exist_ok=True)
    run(
        span_args("graph", lean_module=True)
        + [
            "--out",
            str(RENDERED),
            "--paper-facing",
            "--render",
            "--edge-provenance",
            str(RENDERED / "deps_statements_rendered_edges.json"),
            "--dot",
            str(RENDERED / "deps_statements_rendered.dot"),
        ]
    )
    run(
        dot_args(
            "-Tpdf",
            str(RENDERED / "deps_statements_rendered.dot"),
            "-o",
            str(RENDERED / "deps_statements_rendered.pdf"),
        )
    )
    run(
        dot_args(
            "-Tsvg",
            str(RENDERED / "deps_statements_rendered.dot"),
            "-o",
            str(RENDERED / "deps_statements_rendered.svg"),
        )
    )


def code_block(kind: str, text: str) -> str:
    ticks = "```"
    if ticks in text:
        ticks = "````"
    return f"{ticks}{kind}\n{text.strip()}\n{ticks}"


def prose(text: str) -> str:
    return "".join(part if index % 2 else part.replace("_", r"\_")
                   for index, part in enumerate(re.split(r"(`[^`]*`)", text)))


def unique_lean_decls(entries: list[dict]) -> list[str]:
    return list(
        dict.fromkeys(
            decl
            for entry in entries
            if entry.get("coverage_status") == "checked"
            for decl in entry.get("lean_decls", [])
        )
    )


def string_list(entry: dict, key: str) -> list[str]:
    values = entry.get(key, [])
    if not isinstance(values, list) or not all(isinstance(value, str) for value in values):
        raise SystemExit(f"{entry.get('id', '<unknown>')}: {key} must be a list of strings")
    return values


def validate_ledger(ledger: dict, label_order: dict[str, int]) -> list[dict]:
    entries = ledger.get("entries")
    if not isinstance(entries, list):
        raise SystemExit("span/main.lea: entries must be a list")

    errors: list[str] = []
    entry_ids: set[str] = set()
    label_entries: dict[str, list[str]] = {label: [] for label in label_order}
    for entry in entries:
        entry_id = entry.get("id", "<unknown>")
        if not isinstance(entry_id, str) or not entry_id:
            errors.append("an entry has no nonempty id")
            continue
        if entry_id in entry_ids:
            errors.append(f"{entry_id}: duplicate entry id")
        entry_ids.add(entry_id)

        status = entry.get("coverage_status")
        if status not in COVERAGE_STATUSES:
            errors.append(f"{entry_id}: invalid coverage_status {status!r}")

        try:
            paper_ids = string_list(entry, "paper_ids")
            lean_decls = string_list(entry, "lean_decls")
        except SystemExit as error:
            errors.append(str(error))
            continue

        locator = entry.get("paper_locator")
        if not isinstance(locator, str) or not locator.strip():
            errors.append(f"{entry_id}: paper_locator is required")
        scope_note = entry.get("scope_note")
        if not isinstance(scope_note, str) or not scope_note.strip():
            errors.append(f"{entry_id}: scope_note is required")

        if status == "checked" and not lean_decls:
            errors.append(f"{entry_id}: checked entries need at least one Lean declaration")
        if status in {"documented", "excluded"}:
            reason = entry.get("coverage_reason")
            if not isinstance(reason, str) or not reason.strip():
                errors.append(f"{entry_id}: {status} entries need coverage_reason")
            if lean_decls:
                errors.append(f"{entry_id}: {status} entries cannot claim Lean declarations")
        if status == "gap":
            tracking = entry.get("tracking_reference")
            if not isinstance(tracking, str) or not tracking.strip():
                errors.append(f"{entry_id}: gap entries need tracking_reference")
            if lean_decls:
                errors.append(f"{entry_id}: gap entries cannot claim Lean declarations")

        if paper_ids:
            for paper_id in paper_ids:
                if paper_id not in label_order:
                    errors.append(f"{entry_id}: unknown or commented LaTeX label {paper_id}")
                else:
                    label_entries[paper_id].append(entry_id)
        else:
            anchor = entry.get("paper_anchor")
            offset = entry.get("paper_offset")
            if anchor not in label_order:
                errors.append(f"{entry_id}: unlabeled entry needs a live paper_anchor")
            if not isinstance(offset, int) or offset <= 0:
                errors.append(f"{entry_id}: unlabeled entry needs a positive paper_offset")

    for label, mapped_entries in label_entries.items():
        if not mapped_entries:
            errors.append(f"paper label {label}: no coverage entry")
        elif len(mapped_entries) > 1:
            errors.append(
                f"paper label {label}: mapped by more than one entry: "
                + ", ".join(mapped_entries)
            )

    if errors:
        raise SystemExit("coverage ledger validation failed:\n  " + "\n  ".join(errors))
    return entries


def entry_order(entry: dict, label_order: dict[str, int]) -> tuple[int, int, int, str]:
    paper_ids = string_list(entry, "paper_ids")
    if paper_ids:
        return (min(label_order[paper_id] for paper_id in paper_ids), 0, 0, entry["id"])
    return (
        label_order[entry["paper_anchor"]],
        1,
        entry["paper_offset"],
        entry["id"],
    )


def mentioned_lean_names(signatures: list[str]) -> list[str]:
    return list(dict.fromkeys(name for signature in signatures for name in LEAN_NAME_RE.findall(signature)))


def choose_context_decls(
    entry: dict,
    lean_outputs: dict[str, str],
    main_decls: set[str],
) -> list[str]:
    lean_decls = string_list(entry, "lean_decls")
    explicit_context = string_list(entry, "context_decls")
    hidden_context = set(string_list(entry, "hidden_context_decls"))

    if explicit_context:
        candidates = explicit_context
    else:
        signatures = [lean_outputs[decl] for decl in lean_decls]
        names = mentioned_lean_names(signatures)
        occurrence_order = {name: idx for idx, name in enumerate(names)}
        candidates = [
            name
            for name in names
            if name not in main_decls
            and name not in lean_decls
            and name not in hidden_context
        ]
        candidates.sort(
            key=lambda name: (
                CONTEXT_PRIORITY.get(name, len(CONTEXT_PRIORITY) + occurrence_order[name]),
                occurrence_order[name],
            )
        )
        candidates = candidates[:CONTEXT_LIMIT]

    return [
        name
        for name in dict.fromkeys(candidates)
        if name not in lean_decls and name not in hidden_context
    ]


def context_decls_by_entry(
    entries: list[dict],
    lean_outputs: dict[str, str],
    main_decls: list[str],
) -> dict[str, list[str]]:
    main_decl_set = set(main_decls)
    return {
        entry["id"]: choose_context_decls(entry, lean_outputs, main_decl_set)
        for entry in entries
        if entry.get("coverage_status") == "checked" and entry.get("lean_decls")
    }


def collect_lean_outputs(decls: list[str], *, command: str = "check") -> dict[str, str]:
    if not decls:
        return {}

    OUT.mkdir(parents=True, exist_ok=True)
    probe = OUT / "lean_outputs.lean"
    lines = [
        "module",
        "public import ZkStarks",
        "public section",
        "@[expose] section",
        "",
        "set_option pp.deepTerms true",
        "",
    ]
    line_to_decl: dict[int, str] = {}
    for decl in decls:
        line_to_decl[len(lines) + 1] = decl
        lines.append(f"#{command} {decl}")
    probe.write_text("\n".join(lines) + "\n", encoding="utf-8")

    result = run_capture(["lake", "env", "lean", "--json", str(probe)])
    signatures: dict[str, str] = {}
    for raw in (result.stdout + "\n" + result.stderr).splitlines():
        raw = raw.strip()
        if not raw or not raw.startswith("{"):
            continue
        message = json.loads(raw)
        if message.get("severity") != "information":
            continue
        data = message.get("data")
        if not isinstance(data, str):
            continue
        line = message.get("pos", {}).get("line")
        decl = line_to_decl.get(line)
        if decl:
            signatures[decl] = re.sub(r"\s+$", "", data)

    missing = [decl for decl in decls if decl not in signatures]
    if missing:
        raise SystemExit("missing Lean outputs for: " + ", ".join(missing))
    return signatures


def verso_math(math: str, *, display: bool = False) -> str:
    tick = "`"
    math = re.sub(r"\s+", " ", math.strip())
    math = math.replace(r"\sample", r"\leftarrow")
    math = replace_command(math, "ceil", lambda arg: r"\lceil " + arg + r" \rceil")
    math = replace_command(math, "eqref", lambda key: r"\text{(" + REFERENCES[key] + ")}")
    math = replace_command(math, "ref", lambda key: REFERENCES[key])
    math = math.replace("<", r"\lt ")
    math = math.replace(">", r"\gt ")
    if display and ("&" in math or r"\\" in math) and r"\begin{" not in math:
        math = r"\begin{aligned} " + math + r" \end{aligned}"
    if tick in math:
        math = math.replace(tick, r"\`")
    prefix = "$$" if display else "$"
    return f"{prefix}`{math}`"


DISPLAY_PATTERNS = [
    re.compile(r"\\begin\{equation\*?\}(.*?)\\end\{equation\*?\}", re.S),
    re.compile(r"\\begin\{align\*?\}(.*?)\\end\{align\*?\}", re.S),
    re.compile(r"\\begin\{multline\*?\}(.*?)\\end\{multline\*?\}", re.S),
    re.compile(r"\\\[(.*?)\\\]", re.S),
]


def display_fragments(text: str) -> str:
    parts = []
    start = 0
    for begin, end, argument in command_arguments(text, "intertext"):
        fragment = text[start:begin].strip().removesuffix(r"\\").strip()
        if fragment:
            parts.append(verso_math(fragment, display=True))
        parts.append(normalize_latex_text(argument))
        start = end
    fragment = text[start:].strip()
    if fragment:
        parts.append(verso_math(fragment, display=True))
    return "\n\n".join(parts)


def normalize_display_math(text: str) -> tuple[str, list[str]]:
    displays: list[str] = []

    def save(match: re.Match[str]) -> str:
        displays.append(match.group(1).strip())
        return f"\n\n@@DISPLAY{len(displays) - 1}@@\n\n"

    for pattern in DISPLAY_PATTERNS:
        text = pattern.sub(save, text)
    return text, displays


def isolate_inline_math(text: str) -> tuple[str, list[str]]:
    inlines: list[str] = []

    def repl(match: re.Match[str]) -> str:
        inlines.append(match.group(1).strip())
        return f"@@INLINE{len(inlines) - 1}@@"

    return re.sub(r"\$(.+?)\$", repl, text), inlines


def normalize_latex_text(text: str) -> str:
    text = text.strip()
    text, displays = normalize_display_math(text)
    text, inlines = isolate_inline_math(text)
    text = text.replace(r"\noindent", "").replace("~", " ")
    text = replace_command(text, "ulrich", lambda _: "")
    text = re.sub(r"\\cite\[([^\]]+)\]", r"\1 in \\cite", text)
    text = replace_command(text, "cite", lambda keys: r"\[" + "; ".join(
        CITATIONS[key.strip()] for key in keys.split(",")) + r"\]")
    text = replace_command(text, "eqref", lambda key: "(" + REFERENCES[key] + ")")
    text = replace_command(text, "ref", lambda key: REFERENCES[key])
    text = replace_command(text, "textit", lambda arg: arg)
    text = text.replace(r"\begin{enumerate}", "\n")
    text = text.replace(r"\end{enumerate}", "\n")
    text = text.replace(r"\begin{itemize}", "\n")
    text = text.replace(r"\end{itemize}", "\n")
    text = re.sub(r"\\item\s*", "@@ITEM@@", text)
    text = "\n\n".join(re.sub(r"\s+", " ", paragraph).strip()
                          for paragraph in re.split(r"\n\s*\n", text))
    text = text.replace("@@ITEM@@", "\n\n* ")
    text = re.sub(r"\s*(@@DISPLAY\d+@@)\s*", r"\n\n\1\n\n", text)
    text = prose(text)
    for idx, inline in enumerate(inlines):
        text = text.replace(f"@@INLINE{idx}@@", verso_math(inline))
    for idx, display in enumerate(displays):
        text = text.replace(f"@@DISPLAY{idx}@@", display_fragments(display))
    text = re.sub(r"\n{3,}", "\n\n", text)
    return "\n".join(line.rstrip() for line in text.splitlines()).strip()


def unlabeled_excerpts() -> dict[str, str]:
    text = strip_latex_comments(PAPER.read_text(encoding="utf-8"))
    boundaries = {
        "align:protocol2-decomposition-remark": (
            "The coefficient split takes", r"\end{rem}"),
        "align:residue-envelope": ("Put $Y=", "The residues determine the direct"),
        "align:residue-recovery": ("The residues determine the direct", r"\end{proof}"),
        "align:auxiliary-round": ("After receiving oracle access to the randomized witness", r"For fixed $\alpha$, writing"),
        "paper:auxiliary-expansion": (r"For fixed $\alpha$, writing", r"\begin{cor}"),
        "paper:coordinate-instance": (r"At each $z\in\bar Q$ the simulator", r"\end{proof}"),
        "align:coordinate-budgets": (r"For $Q=Q_F\cup Q_D$, we have", "For the FFT decomposition of Protocol"),
        "align:coordinate-fft": ("For the FFT decomposition of Protocol", r"\section{Practical considerations}"),
        "paper:practice-commitment-cost": (
            "The size of the evaluation domain $D$ can be kept", "For evaluating the FFT costs"),
        "paper:practice-arithmetic-cost": (
            "Hence the overall increase of the arithmetic cost", r"On \ifanon"),
        "paper:fiat-shamir": ("The prover hashes each Merkle leaf", r"\section{Formalization in Lean}"),
        "align:visible-abort": ("If the prover visibly aborts", "One may attempt"),
        "align:appendix-critical-point-failures": (
            "It now depends on the position of forward and backward", "To mitigate the propagation"),
        "align:appendix-muted-constraint": (
            "This leads to the following weakened", "We note that soundness"),
        "paper:appendix-fractional-guidance": (
            "In certain applications (e.g. zero-knowledge virtual machines)", r"\end{document}"),
        "align:cyclic": ("In the presence of critical points,", "For fixed columns with unequal"),
        "paper:permutation-soundness": ("For fixed columns with unequal", "In certain applications (e.g."),
    }
    result = {}
    for entry, (begin, end) in boundaries.items():
        start = text.index(begin)
        result[entry] = text[start:text.index(end, start)].strip()
    return result


def write_literate(
    entries: list[dict],
    label_order: dict[str, int],
    latex_statements: dict[str, str],
    lean_outputs: dict[str, str],
    entry_context_decls: dict[str, list[str]],
    printed_decls: set[str],
) -> None:
    paper_payload = json.loads((OUT / "paper_spine.json").read_text(encoding="utf-8"))
    paper_by_id = {obj["id"]: obj for obj in paper_payload["objects"]}
    excerpts = unlabeled_excerpts()
    entries = sorted(entries, key=lambda entry: entry_order(entry, label_order))
    status_counts = {
        status: sum(entry["coverage_status"] == status for entry in entries)
        for status in COVERAGE_STATUSES
    }
    formal_total = status_counts["checked"] + status_counts["gap"]
    formal_coverage = (
        f"{status_counts['checked']}/{formal_total}"
        if formal_total
        else "not applicable"
    )
    gap_count = status_counts["gap"]
    gap_summary = "`1` is a gap" if gap_count == 1 else f"`{gap_count}` are gaps"

    lines: list[str] = [
        "module",
        "public import VersoManual",
        "public import ZkStarks",
        "public import ZkStarksCompare.Layout",
        "public section",
        "@[expose] section",
        "",
        "open Verso.Genre Manual",
        "open Verso.Genre.Manual.InlineLean",
        "",
        "set_option pp.deepTerms true",
        "",
        "-- Verso generates range-free syntax in this proof-free document. Mathlib's",
        "-- tactic-suggestion linters cannot inspect it, so only those linters are disabled.",
        "set_option linter.tacticAnalysis false",
        "set_option linter.tacticAnalysis.introMerge false",
        "set_option linter.tacticAnalysis.rwMerge false",
        "set_option linter.tacticAnalysis.mergeWithGrind false",
        "set_option linter.tacticAnalysis.terminalToGrind false",
        "set_option linter.tacticAnalysis.omegaToLia false",
        "set_option linter.tacticAnalysis.regressions.linarithToGrind false",
        "set_option linter.tacticAnalysis.regressions.omegaToLia false",
        "set_option linter.tacticAnalysis.regressions.ringToGrind false",
        "#doc (Manual) \"Paper claim ledger\" =>",
        "",
        "This chapter follows the paper's section and statement order. Each item",
        "shows its coverage status, source locator, scope, paper text, and exact",
        "Lean declarations. The signatures and printed definitions below are checked by Lean.",
        "",
        f"The ledger contains `{len(entries)}` items. Of these, `{status_counts['checked']}` are checked,",
        f"`{status_counts['documented']}` are documented, {gap_summary}, and",
        f"`{status_counts['excluded']}` are excluded. Formal coverage is `{formal_coverage}`.",
        "This fraction counts checked rows among rows marked checked or gap. It does",
        "not count documented rows or measure how much of each mathematical claim is proved.",
        "",
    ]

    stats = json.loads((OUT / "stats.json").read_text(encoding="utf-8"))
    native = stats["alignment"]
    lines.extend([
        f"Span's native environment inventory reports `{stats['paper']['objects']}` paper objects,",
        f"`{native['fully_formalized_matches']}` fully formalized matches, and `{native['coverage_pct']}%` coverage.",
        f"Its `{native['entries']}` alignment entries include `{native['coherent']}` coherent,",
        f"`{native['paper_half']}` paper-only, `{native['lean_half']}` Lean-only, and `{native['incoherent']}` incoherent spans.",
        "The curated ledger also tracks supporting equations, section containers, and",
        "unlabeled claims. Local regeneration writes native Span diagnostics to",
        "`build/span/compare.txt` and `build/span/stats.json` for separate inspection.",
        "",
    ])

    display_idx = 0
    previous_group = None
    for entry in entries:
        title = entry.get("title") or entry["id"]
        paper_ids = string_list(entry, "paper_ids")
        lean_decls = string_list(entry, "lean_decls")
        status = entry["coverage_status"]
        anchor = paper_ids[0] if paper_ids else entry["paper_anchor"]
        group = GROUPS[anchor]
        if group != previous_group:
            lines.extend([f"# {group}", ""])
            previous_group = group
        display_idx += 1
        lines.extend(
            [
                f"## {title}",
                "",
                ":::claimMeta",
                f"Coverage status is `{status}`.",
                "",
                f"The paper location is {prose(entry['paper_locator'])}.",
                "",
                prose(entry["scope_note"]),
                "",
                ":::",
                "",
                "::::claimComparison",
                ":::paperColumn",
            ]
        )
        lines.extend(["Paper statement", ""])
        found_statement = False
        for pid in paper_ids:
            obj = paper_by_id.get(pid)
            statement = latex_statements.get(pid)
            if (obj and not pid.startswith(("cor:", "tab:"))
                    and obj["location"]["env"] not in {"align", "align*", "equation", "equation*"}):
                statement = obj["statement"]
                if obj["location"]["env"] == "displaymath":
                    statement = r"\[" + statement + r"\]"
            if statement:
                found_statement = True
                lines.extend([normalize_latex_text(statement), ""])
        if not found_statement:
            lines.extend([normalize_latex_text(excerpts[entry["id"]]), ""])

        lines.extend([":::", "", ":::leanColumn"])

        if status != "checked":
            lines.extend(
                [
                    "Lean coverage",
                    "",
                    prose(entry.get("coverage_reason", entry["scope_note"]))
                    if entry.get("coverage_reason") != entry["scope_note"]
                    else "The excerpt is documented here without a corresponding Lean proof.",
                    "",
                ]
            )
            if status == "gap":
                lines.extend(
                    [
                        f"The tracking reference is {prose(entry['tracking_reference'])}.",
                        "",
                    ]
                )
            lines.extend([":::", "::::", ""])
            continue

        lines.extend(["Lean declaration" + ("s" if len(lean_decls) > 1 else ""), ""])
        for decl_idx, decl in enumerate(lean_decls, 1):
            output_name = f"lean_output_{display_idx}_{decl_idx}"
            lines.extend(
                [
                    code_block(
                        f"lean -show (name := {output_name})",
                        f"#{'print' if decl in printed_decls else 'check'} {decl}",
                    ),
                    "",
                    code_block(f"leanOutput {output_name}", lean_outputs[decl]),
                    "",
                ]
            )
        context_decls = entry_context_decls.get(entry["id"], [])
        if context_decls:
            lines.extend(["Lean context", ""])
        for context_idx, decl in enumerate(context_decls, 1):
            output_name = f"lean_context_{display_idx}_{context_idx}"
            lines.extend(
                [
                    code_block(
                        f"lean -show (name := {output_name})",
                        f"#{'print' if decl in printed_decls else 'check'} {decl}",
                    ),
                    "",
                    code_block(f"leanOutput {output_name}", lean_outputs[decl]),
                    "",
                ]
            )
        lines.extend([":::", "::::", ""])

    LITERATE.write_text("\n".join(lines).rstrip() + "\n", encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--validate-only",
        action="store_true",
        help="validate the coverage ledger and checked Lean declarations without regenerating",
    )
    args = parser.parse_args()

    ledger = json.loads(LEDGER.read_text(encoding="utf-8"))
    label_order, latex_statements = paper_label_inventory()
    entries = validate_ledger(ledger, label_order)
    for entry in entries:
        for label in entry.get("paper_ids", []):
            if not REFERENCES[label]:
                REFERENCES[label] = entry.get("title", label)
    main_decls = unique_lean_decls(entries)
    lean_outputs = collect_lean_outputs(main_decls)
    if args.validate_only:
        print(
            f"validated {len(entries)} coverage entries, {len(label_order)} live labels, "
            f"and {len(main_decls)} checked Lean declarations"
        )
        return

    refresh_span_artifacts()
    entry_context_decls = context_decls_by_entry(entries, lean_outputs, main_decls)
    context_decls = list(
        dict.fromkeys(
            decl
            for decls in entry_context_decls.values()
            for decl in decls
        )
    )
    if context_decls:
        lean_outputs.update(collect_lean_outputs(context_decls))
    printed_decls = {decl for decl, output in lean_outputs.items()
                     if re.search(r": (?:Type(?: \S+)?|Prop)$", output)}
    lean_outputs.update(collect_lean_outputs(sorted(printed_decls), command="print"))
    write_literate(
        entries,
        label_order,
        latex_statements,
        lean_outputs,
        entry_context_decls,
        printed_decls,
    )
    print(f"wrote {LITERATE.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
