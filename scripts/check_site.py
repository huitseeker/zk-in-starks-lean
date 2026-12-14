#!/usr/bin/env python3
"""Check the rendered paper crosswalk for completeness and broken local links."""

from __future__ import annotations

import html
import json
import re
import subprocess
import sys
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "span" / "main.lea"


class PageParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.refs: list[str] = []
        self.classes: list[str] = []
        self.text: list[str] = []
        self.base_href = ""
        self.code_depth = 0
        self.code_text: list[str] = []
        self.maths: list[dict] = []
        self.current_math: dict | None = None

    def handle_starttag(self, _tag: str, attrs: list[tuple[str, str | None]]) -> None:
        values = dict(attrs)
        if _tag == "code":
            self.code_depth += 1
            classes = (values.get("class") or "").split()
            if "math" in classes:
                self.current_math = {"tex": "", "displayMode": "display" in classes}
        if _tag == "base" and values.get("href"):
            self.base_href = values["href"]
        for name in ("href", "src"):
            if _tag != "base" and values.get(name):
                self.refs.append(values[name])
        if values.get("class"):
            self.classes.extend(values["class"].split())

    def handle_data(self, data: str) -> None:
        self.text.append(data)
        if self.code_depth:
            self.code_text.append(data)
        if self.current_math is not None:
            self.current_math["tex"] += data

    def handle_endtag(self, tag: str) -> None:
        if tag == "code":
            self.code_depth -= 1
            if self.current_math is not None:
                self.maths.append(self.current_math)
                self.current_math = None


def parse_page(path: Path) -> PageParser:
    parser = PageParser()
    parser.feed(path.read_text(encoding="utf-8"))
    return parser


def local_target(site: Path, source: Path, base_href: str, reference: str) -> Path:
    parsed = urlsplit(html.unescape(reference))
    raw_path = unquote(parsed.path)
    if raw_path.startswith("/"):
        target = site / raw_path.lstrip("/")
    elif raw_path:
        target = source.parent / base_href / raw_path
    else:
        target = source
    if raw_path.endswith("/") or target.is_dir():
        target /= "index.html"
    return target.resolve()


def check_reference(
    site: Path,
    source: Path,
    reference: str,
    base_href: str,
    failures: list[str],
) -> None:
    parsed = urlsplit(html.unescape(reference))
    if parsed.scheme or parsed.netloc or reference.startswith(("mailto:", "data:", "javascript:")):
        return
    target = local_target(site, source, base_href, reference)
    try:
        target.relative_to(site)
    except ValueError:
        failures.append(f"{source.relative_to(site)}: link escapes site: {reference}")
        return
    if not target.exists():
        failures.append(f"{source.relative_to(site)}: missing local target: {reference}")
        return


def check_math(site: Path, pages: dict[Path, PageParser], failures: list[str]) -> None:
    """Parse every formula with the same KaTeX bundle loaded by the site."""
    maths = [dict(math, page=str(path.relative_to(site)))
             for path, page in pages.items() for math in page.maths]
    script = """
const fs = require('node:fs');
const katex = require(process.argv[1]);
const maths = JSON.parse(fs.readFileSync(0, 'utf8'));
const failures = [];
for (const math of maths) {
  try { katex.renderToString(math.tex, {displayMode: math.displayMode, throwOnError: true}); }
  catch (error) { failures.push(`${math.page}: ${error.message}`); }
}
process.stdout.write(JSON.stringify(failures));
"""
    result = subprocess.run(
        ["node", "-e", script, str(site / "-verso-data" / "katex" / "katex.js")],
        input=json.dumps(maths), text=True, capture_output=True, check=True, timeout=30,
    )
    failures.extend(json.loads(result.stdout))


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_site.py HTML_MULTI_DIRECTORY")
    site = Path(sys.argv[1]).resolve()
    index = site / "index.html"
    if not index.is_file():
        raise SystemExit(f"missing rendered site index: {index}")

    html_files = sorted(site.rglob("*.html"))
    pages = {path.resolve(): parse_page(path) for path in html_files}
    failures: list[str] = []
    stylesheet = site / "-verso-data" / "zk-starks-comparison.css"
    if not stylesheet.is_file():
        failures.append("custom comparison stylesheet is missing")
    elif stylesheet.read_bytes() != (ROOT / "ZkStarksCompare" / "comparison.css").read_bytes():
        failures.append("stale embedded stylesheet, rebuild ZkStarksCompare.Main from source")

    for source, page in pages.items():
        if r"\_" in "".join(page.code_text):
            failures.append(f"{source.relative_to(site)}: escaped underscore in code")
        if "katex-error" in page.classes:
            failures.append(f"{source.relative_to(site)}: KaTeX parse error")
        if "-verso-data/zk-starks-comparison.css" not in page.refs:
            failures.append(
                f"{source.relative_to(site)}: custom comparison stylesheet is not loaded"
            )
        for reference in page.refs:
            check_reference(site, source, reference, page.base_href, failures)

    css_url = re.compile(r"url\(\s*(['\"]?)([^)'\"]+)\1\s*\)")
    for source in site.rglob("*.css"):
        for match in css_url.finditer(source.read_text(encoding="utf-8")):
            check_reference(site, source.resolve(), match.group(2), "", failures)

    ledger = json.loads(LEDGER.read_text(encoding="utf-8"))
    entries = ledger["entries"]
    all_text = " ".join(" ".join(page.text) for page in pages.values())
    all_classes = [name for page in pages.values() for name in page.classes]
    for entry in entries:
        title = entry.get("title") or entry["id"]
        if title not in all_text:
            failures.append(f"paper entry is absent from rendered site: {title}")

    counts = {
        status: sum(entry["coverage_status"] == status for entry in entries)
        for status in ("checked", "documented", "gap", "excluded")
    }
    formal_total = counts["checked"] + counts["gap"]
    gap_summary = "1 is a gap" if counts["gap"] == 1 else f"{counts['gap']} are gaps"
    summary_fragments = [
        f"The ledger contains {len(entries)} items",
        f"Of these, {counts['checked']} are checked",
        f"{counts['documented']} are documented, {gap_summary}",
        f"{counts['excluded']} are excluded",
        f"Formal coverage is {counts['checked']}/{formal_total}",
    ]
    normalized_text = re.sub(r"\s+", " ", all_text)
    for fragment in summary_fragments:
        if fragment not in normalized_text:
            failures.append(f"coverage summary is missing: {fragment}")

    for class_name in ("claim-meta", "claim-comparison", "paper-column", "lean-column"):
        actual = all_classes.count(class_name)
        if actual != len(entries):
            failures.append(
                f"expected {len(entries)} rendered {class_name!r} containers, found {actual}"
            )

    actual_columns = all_classes.count("claim-column")
    if actual_columns != 2 * len(entries):
        failures.append(
            f"expected {2 * len(entries)} claim-column containers, found {actual_columns}"
        )

    if stylesheet.is_file():
        css = stylesheet.read_text(encoding="utf-8")
        required_rules = (
            "--verso-content-max-width: 90rem",
            "grid-template-columns: minmax(0, 1fr) minmax(0, 1fr)",
            "@media screen and (max-width: 70rem)",
            "white-space: pre-wrap",
            "overflow-wrap: anywhere",
            "overflow-x: visible",
        )
        for rule in required_rules:
            if rule not in css:
                failures.append(f"custom stylesheet is missing rule: {rule}")

    check_math(site, pages, failures)

    if failures:
        print("rendered site check failed:", file=sys.stderr)
        for failure in failures:
            print(f"  - {failure}", file=sys.stderr)
        raise SystemExit(1)
    print(
        f"checked {len(html_files)} pages, {len(entries)} paper entries, "
        "all local links, KaTeX formulas, code spans, and comparison layout markup"
    )


if __name__ == "__main__":
    main()
