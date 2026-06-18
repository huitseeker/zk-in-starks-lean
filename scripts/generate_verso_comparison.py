#!/usr/bin/env python3
"""Regenerate span artifacts and the Verso paper/Lean crosswalk chapter."""

from __future__ import annotations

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
CROSSWALK = ROOT / "ZkStarksCompare" / "Crosswalk.lean"
LITERATE = ROOT / "ZkStarksCompare" / "Literate.lean"


def paper_tex() -> Path:
    configured = os.environ.get("PAPER_TEX")
    if configured:
        path = Path(configured).expanduser()
        return path if path.is_absolute() else ROOT / path

    vendored = ROOT / "paper" / "zk-in-starks" / "main.tex"
    if vendored.exists():
        return vendored

    return ROOT.parent / "zk-in-starks-paper" / "main.tex"


PAPER = paper_tex()


def span_exe() -> str:
    configured = os.environ.get("SPAN")
    if configured:
        return configured
    found = shutil.which("span")
    if found:
        return found
    fallback = Path.home() / ".venv" / "bin" / "span"
    if fallback.exists():
        return str(fallback)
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


def fence(text: str) -> str:
    ticks = "```"
    if ticks in text:
        ticks = "````"
    return f"{ticks}\n{text.strip()}\n{ticks}"


def code_block(kind: str, text: str) -> str:
    ticks = "```"
    if ticks in text:
        ticks = "````"
    return f"{ticks}{kind}\n{text.strip()}\n{ticks}"


def prose(text: str) -> str:
    return text.replace("_", r"\_")


def unique_lean_decls(entries: list[dict]) -> list[str]:
    return list(
        dict.fromkeys(
            decl
            for entry in entries
            for decl in entry.get("lean_decls", [])
        )
    )


def collect_lean_outputs(decls: list[str]) -> dict[str, str]:
    if not decls:
        return {}

    probe = OUT / "lean_outputs.lean"
    lines = [
        "import ZkStarks",
        "",
        "set_option pp.deepTerms true",
        "set_option linter.tacticAnalysis false",
        "set_option linter.tacticAnalysis.introMerge false",
        "set_option linter.tacticAnalysis.rwMerge false",
        "set_option linter.tacticAnalysis.mergeWithGrind false",
        "set_option linter.tacticAnalysis.terminalToGrind false",
        "set_option linter.tacticAnalysis.omegaToCutsat false",
        "set_option linter.tacticAnalysis.regressions.linarithToGrind false",
        "set_option linter.tacticAnalysis.regressions.omegaToCutsat false",
        "set_option linter.tacticAnalysis.regressions.ringToGrind false",
        "set_option linter.style.longLine false",
        "",
    ]
    line_to_decl: dict[int, str] = {}
    for decl in decls:
        line_to_decl[len(lines) + 1] = decl
        lines.append(f"#check {decl}")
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
    math = re.sub(r"\\eqref\{([^}]+)\}", r"\\text{(\\ref{\1})}", math)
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
    if "$" not in text and "\\begin" not in text and "\\[" not in text:
        if text.startswith("\\") or "=" in text:
            return verso_math(text.rstrip("."), display=True)

    text, displays = normalize_display_math(text)
    text = text.replace(r"\noindent", "")
    text = re.sub(r"\\ulrich\{[^{}]*\}", "", text)
    text = re.sub(r"\\cite\{([^}]+)\}", r"`\1`", text)
    text = re.sub(r"\\eqref\{([^}]+)\}", r"`\1`", text)
    text = re.sub(r"\\ref\{([^}]+)\}", r"\1", text)
    text = re.sub(r"\\textit\{([^}]+)\}", r"\1", text)
    text = text.replace(r"\begin{enumerate}", "\n")
    text = text.replace(r"\end{enumerate}", "\n")
    text = re.sub(r"\\item\s*", "\n* ", text)
    text = re.sub(r"\s+", " ", text)
    text = text.replace(" * ", "\n\n* ")
    text = text.replace(" @@DISPLAY", "\n\n@@DISPLAY")
    text = text.replace("@@ ", "@@\n\n")
    text, inlines = isolate_inline_math(text)
    text = prose(text)
    for idx, inline in enumerate(inlines):
        text = text.replace(f"@@INLINE{idx}@@", verso_math(inline))
    for idx, display in enumerate(displays):
        text = text.replace(f"@@DISPLAY{idx}@@", verso_math(display, display=True))
    text = re.sub(r"\n{3,}", "\n\n", text)
    return text.strip()


def write_crosswalk() -> None:
    ledger = json.loads(LEDGER.read_text(encoding="utf-8"))
    paper_payload = json.loads((OUT / "paper_spine.json").read_text(encoding="utf-8"))
    stats = json.loads((OUT / "stats.json").read_text(encoding="utf-8"))
    paper_by_id = {obj["id"]: obj for obj in paper_payload["objects"]}
    entries = ledger["entries"]
    check_decls = unique_lean_decls(entries)

    lines: list[str] = [
        "import VersoManual",
        "import ZkStarks",
        "",
        "open Verso.Genre Manual",
        "open Verso.Genre.Manual.InlineLean",
        "",
        "set_option linter.tacticAnalysis false",
        "set_option linter.tacticAnalysis.introMerge false",
        "set_option linter.tacticAnalysis.rwMerge false",
        "set_option linter.tacticAnalysis.mergeWithGrind false",
        "set_option linter.tacticAnalysis.terminalToGrind false",
        "set_option linter.tacticAnalysis.omegaToCutsat false",
        "set_option linter.tacticAnalysis.regressions.linarithToGrind false",
        "set_option linter.tacticAnalysis.regressions.omegaToCutsat false",
        "set_option linter.tacticAnalysis.regressions.ringToGrind false",
        "set_option linter.style.longLine false",
        "",
        "/- Generated declaration checks. These are displayed again in the manual body. -/",
        "namespace ZkStarksCompare.CrosswalkChecks",
        *[f"#check {decl}" for decl in check_decls],
        "end ZkStarksCompare.CrosswalkChecks",
        "",
        "#doc (Manual) \"Generated Crosswalk\" =>",
        "",
        "This chapter is generated by `scripts/generate_verso_comparison.py`.",
        "",
        "Regenerated span summary:",
        "",
        f"* entries: `{stats['alignment']['entries']}`;",
        f"* coherent spans: `{stats['alignment']['coherent']}`;",
        f"* paper half-spans: `{stats['alignment']['paper_half']}`;",
        f"* Lean half-spans: `{stats['alignment']['lean_half']}`;",
        f"* incoherent spans: `{stats['alignment']['incoherent']}`.",
        "",
    ]

    for idx, entry in enumerate(entries, 1):
        title = entry.get("title") or entry["id"]
        paper_ids = entry.get("paper_ids", [])
        lean_decls = entry.get("lean_decls", [])
        status = "paper-half" if not lean_decls else "coherent"
        lines.extend(
            [
                f"# {idx}. {title}",
                "",
                f"* span id: `{entry['id']}`",
                f"* kind: `{entry.get('kind', '')}`",
                f"* status: `{status}`",
                "* paper labels: "
                + (", ".join(f"`{pid}`" for pid in paper_ids) if paper_ids else "`-`"),
                "* Lean declarations: "
                + (
                    ", ".join(f"`{decl}`" for decl in lean_decls)
                    if lean_decls
                    else "`-`"
                ),
                "",
            ]
        )
        note = entry.get("note")
        if note:
            lines.extend(["Note:", "", prose(note), ""])
        for pid in paper_ids:
            obj = paper_by_id.get(pid)
            statement = (obj or {}).get("statement")
            if statement:
                lines.extend(["Paper statement:", "", fence(statement), ""])
        if lean_decls:
            checks = "\n".join(f"#check {decl}" for decl in lean_decls)
            lines.extend(["Lean declarations:", "", fence(checks), ""])

    CROSSWALK.write_text("\n".join(lines).rstrip() + "\n", encoding="utf-8")


def write_literate(lean_outputs: dict[str, str]) -> None:
    ledger = json.loads(LEDGER.read_text(encoding="utf-8"))
    paper_payload = json.loads((OUT / "paper_spine.json").read_text(encoding="utf-8"))
    stats = json.loads((OUT / "stats.json").read_text(encoding="utf-8"))
    paper_by_id = {obj["id"]: obj for obj in paper_payload["objects"]}
    entries = ledger["entries"]

    lines: list[str] = [
        "import VersoManual",
        "import ZkStarks",
        "",
        "open Verso.Genre Manual",
        "open Verso.Genre.Manual.InlineLean",
        "",
        "set_option pp.deepTerms true",
        "set_option linter.tacticAnalysis false",
        "set_option linter.tacticAnalysis.introMerge false",
        "set_option linter.tacticAnalysis.rwMerge false",
        "set_option linter.tacticAnalysis.mergeWithGrind false",
        "set_option linter.tacticAnalysis.terminalToGrind false",
        "set_option linter.tacticAnalysis.omegaToCutsat false",
        "set_option linter.tacticAnalysis.regressions.linarithToGrind false",
        "set_option linter.tacticAnalysis.regressions.omegaToCutsat false",
        "set_option linter.tacticAnalysis.regressions.ringToGrind false",
        "set_option linter.style.longLine false",
        "",
        "#doc (Manual) \"Literate Paper\" =>",
        "",
        "This chapter is generated by `scripts/generate_verso_comparison.py`.",
        "",
        "It puts each span-selected paper statement next to Lean's checked",
        "`#check` output for the statement or definition that backs it.",
        "Paper-only remarks and ledger support rows without Lean declarations",
        "remain in the generated crosswalk.",
        "",
        f"The current ledger has `{stats['alignment']['entries']}` entries, with",
        f"`{stats['alignment']['coherent']}` coherent paper-to-Lean spans and",
        f"`{stats['alignment']['paper_half']}` paper-only spans.",
        "",
    ]

    display_idx = 0
    for entry in entries:
        title = entry.get("title") or entry["id"]
        paper_ids = entry.get("paper_ids", [])
        lean_decls = entry.get("lean_decls", [])
        if not paper_ids or not lean_decls:
            continue
        display_idx += 1
        status = "paper-half" if not lean_decls else "coherent"
        lines.extend(
            [
                f"# {display_idx}. {title}",
                "",
                f"Span `{entry['id']}` is `{status}`.",
                "",
                "Paper labels: "
                + (", ".join(f"`{pid}`" for pid in paper_ids) if paper_ids else "`-`")
                + ".",
                "",
            ]
        )
        note = entry.get("note")
        if note:
            lines.extend(["Comparison note:", "", prose(note), ""])
        lines.extend(["Paper statement:", ""])
        for pid in paper_ids:
            obj = paper_by_id.get(pid)
            statement = (obj or {}).get("statement")
            if statement:
                lines.extend([normalize_latex_text(statement), ""])
        lines.extend(["Lean statement" + ("s:" if len(lean_decls) > 1 else ":"), ""])
        for decl_idx, decl in enumerate(lean_decls, 1):
            output_name = f"lean_output_{display_idx}_{decl_idx}"
            lines.extend(
                [
                    code_block(
                        f"lean -show (name := {output_name})",
                        f"#check {decl}",
                    ),
                    "",
                    code_block(f"leanOutput {output_name}", lean_outputs[decl]),
                    "",
                ]
            )

    LITERATE.write_text("\n".join(lines).rstrip() + "\n", encoding="utf-8")


def main() -> None:
    refresh_span_artifacts()
    entries = json.loads(LEDGER.read_text(encoding="utf-8"))["entries"]
    lean_outputs = collect_lean_outputs(unique_lean_decls(entries))
    write_crosswalk()
    write_literate(lean_outputs)
    print(f"wrote {CROSSWALK.relative_to(ROOT)}")
    print(f"wrote {LITERATE.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
