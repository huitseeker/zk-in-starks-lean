# Span correspondence workflow

`span/main.lea` is the source of truth for the paper coverage map. Set
`PAPER_TEX` to a local LaTeX source for IACR ePrint 2024/1037 when regenerating
the comparison. Its default is the untracked local path
`paper/zk-in-starks/main.tex`. Generated Span artifacts are written under
`build/span/`, and the reader-facing chapter is `ZkStarksCompare/Literate.lean`.

## Coverage statuses

Every live LaTeX label appears in exactly one ledger entry. Important
unlabelled claims use a `paper_anchor` and `paper_offset` to place them in the
paper's reading order.

- `checked` entries name Lean declarations that compile in the generated
  chapter.
- `documented` entries cover explanatory text or cost analysis and give a
  reason for having no Lean theorem.
- `gap` entries describe a missing formal result and include a tracking
  reference.
- `excluded` entries are editorial or bibliographic material with a stated
  reason for exclusion.

Only `checked` entries count as formalized coverage. Section containers and
documented analysis remain visible in the generated table of contents.

## Validation and regeneration

Validate all statuses, live labels, paper anchors, and checked declarations:

```bash
python3 scripts/generate_verso_comparison.py --validate-only
```

Regenerate Span artifacts and the Verso chapter:

```bash
python3 scripts/generate_verso_comparison.py
```

The generator obtains declaration signatures from live `#check` commands and
prints structure fields and definitions returning `Type` or `Prop` with `#print`.
Generation fails when a checked declaration is missing. It also fails when a
paper label has no coverage status, a gap has no tracking reference, or an
unlabelled entry has no paper anchor.

The repository's strict check script runs paper validation and regeneration
drift checking when the local LaTeX source exists. It always builds the Lean
targets and renders and checks the site. Use the local paper source when
checking a ledger change.

```bash
scripts/check.sh
```
