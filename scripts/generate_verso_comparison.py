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
            "ZkStarks.ProtocolTranscript",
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
            "ZkStarks.deterministicHonestTranscriptMeasure",
            "ZkStarks.deterministicSimulatorTranscriptMeasure",
            "ZkStarks.AIRConstraintSystem",
            "ZkStarks.AIRChallenges",
            "ZkStarks.AIRProtocolField",
            "ZkStarks.AIRLayerTwoImplementationOver",
            "ZkStarks.AIRPaperFieldSetup",
            "ZkStarks.AIRPaperQuerySetSetup",
            "ZkStarks.AIRQbarWitnessMeasureInterface",
            "ZkStarks.AIRLayerTwoCosetReconstructionData",
            "ZkStarks.AIRLayerTwoSplittingFieldEnvironment",
            "ZkStarks.airDeepFullQueryDomain",
            "ZkStarks.airFRIFullQueryDomain",
            "ZkStarks.airLayerTwoMaskingBudget",
            "ZkStarks.CanonicalJointDistributionIndependent",
            "ZkStarks.CanonicalProtocolZK",
            "ZkStarks.CanonicalLayerTwoZK",
            "ZkStarks.CanonicalQuotientMeasureInterface",
            "ZkStarks.CanonicalQuotientSpace",
            "ZkStarks.CanonicalQuotientRandomizerSpace",
            "ZkStarks.JointCanonicalSpace",
            "ZkStarks.JointEvaluationSpace",
            "ZkStarks.LagrangeEvaluationIndependent",
            "ZkStarks.LagrangeFullProtocolZK",
            "ZkStarks.LagrangeFullLayerTwoTranscript",
            "ZkStarks.LagrangeFullWitnessQueryEmbedding",
            "ZkStarks.LagrangeFullQuotientQueryEmbedding",
            "ZkStarks.LagrangeQuotientEvaluationSpace",
            "ZkStarks.LagrangePaperSelectorIdentities",
            "ZkStarks.LagrangePaperQuotientDecompositionFacts",
            "ZkStarks.RandomizedLagrangeComponents",
        ]
    )
}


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


def strip_latex_comments(text: str) -> str:
    """Remove comments while preserving line breaks and escaped percent signs."""
    return "\n".join(re.sub(r"(?<!\\)%.*", "", line) for line in text.splitlines())


def display_statement_for_label(text: str, label_match: re.Match[str]) -> str:
    """Extract the display or section title containing one live LaTeX label."""
    label_pos = label_match.start()
    for begin in reversed(list(DISPLAY_ENV_RE.finditer(text, 0, label_pos))):
        end_token = rf"\end{{{begin.group(1)}}}"
        end_pos = text.find(end_token, begin.end())
        if end_pos >= label_match.end():
            statement = text[begin.end():end_pos]
            statement = LABEL_RE.sub("", statement)
            return "\\[\n" + statement.strip() + "\n\\]"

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
    text = strip_latex_comments(PAPER.read_text(encoding="utf-8"))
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


def collect_lean_outputs(decls: list[str]) -> dict[str, str]:
    if not decls:
        return {}

    OUT.mkdir(parents=True, exist_ok=True)
    probe = OUT / "lean_outputs.lean"
    lines = [
        "import ZkStarks",
        "",
        "set_option pp.deepTerms true",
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


def write_literate(
    entries: list[dict],
    label_order: dict[str, int],
    latex_statements: dict[str, str],
    lean_outputs: dict[str, str],
    entry_context_decls: dict[str, list[str]],
) -> None:
    paper_payload = json.loads((OUT / "paper_spine.json").read_text(encoding="utf-8"))
    paper_by_id = {obj["id"]: obj for obj in paper_payload["objects"]}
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
        "Lean declarations. Checked declarations are compiled below with `#check`.",
        "",
        f"The ledger contains `{len(entries)}` items. Of these, `{status_counts['checked']}` are checked,",
        f"`{status_counts['documented']}` are documented, `{status_counts['gap']}` are gaps, and",
        f"`{status_counts['excluded']}` excluded. Formal coverage is `{formal_coverage}`.",
        "",
    ]

    display_idx = 0
    for entry in entries:
        title = entry.get("title") or entry["id"]
        paper_ids = string_list(entry, "paper_ids")
        lean_decls = string_list(entry, "lean_decls")
        status = entry["coverage_status"]
        display_idx += 1
        lines.extend(
            [
                f"# {title}",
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
            statement = (obj or {}).get("statement") or latex_statements.get(pid)
            if statement:
                found_statement = True
                lines.extend([normalize_latex_text(statement), ""])
        if not found_statement:
            lines.extend(["The source is identified by the paper locator above.", ""])

        lines.extend([":::", "", ":::leanColumn"])

        if status != "checked":
            lines.extend(
                [
                    "Lean coverage",
                    "",
                    prose(entry.get("coverage_reason", entry["scope_note"])),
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
                        f"#check {decl}",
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
                        f"#check {decl}",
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
    write_literate(
        entries,
        label_order,
        latex_statements,
        lean_outputs,
        entry_context_decls,
    )
    print(f"wrote {LITERATE.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
