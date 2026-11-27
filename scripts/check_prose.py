#!/usr/bin/env python3
"""Reject a small set of mechanical writing defects in changed Markdown."""

from __future__ import annotations

import re
import sys
from pathlib import Path

BANNED = (
    (re.compile(r"\b(?:delve|tapestry|seamless(?:ly)?|supercharge)\b", re.I), "inflated wording"),
    (re.compile(r"\b(?:moreover|furthermore|in conclusion|in summary)\b", re.I), "formulaic transition"),
    (re.compile(r"\bnot\s+(?:just|only|merely)\b", re.I), "not-only escalation"),
    (re.compile(r"\bit is (?:important to note|worth noting|worth to note)\b", re.I), "empty note preface"),
)


def prose_lines(text: str) -> list[tuple[int, str]]:
    result: list[tuple[int, str]] = []
    in_code = False
    in_frontmatter = False
    for number, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        if number == 1 and stripped == "---":
            in_frontmatter = True
            continue
        if in_frontmatter:
            if stripped == "---":
                in_frontmatter = False
            continue
        if stripped.startswith("```"):
            in_code = not in_code
            continue
        if in_code:
            continue
        line = re.sub(r"`[^`]+`", "", line)
        line = re.sub(r"https?://\S+", "", line)
        result.append((number, line))
    return result


def main() -> None:
    failures: list[str] = []
    for name in sys.argv[1:]:
        path = Path(name)
        if not path.is_file():
            failures.append(f"{name}: file does not exist")
            continue
        for number, line in prose_lines(path.read_text(encoding="utf-8")):
            for pattern, reason in BANNED:
                if pattern.search(line):
                    failures.append(f"{name}:{number}: {reason}")
            if "—" in line:
                failures.append(f"{name}:{number}: em dash")
    if failures:
        print("prose check failed:", file=sys.stderr)
        for failure in failures:
            print(f"  - {failure}", file=sys.stderr)
        raise SystemExit(1)
    print(f"checked prose in {len(sys.argv) - 1} Markdown file(s)")


if __name__ == "__main__":
    main()
