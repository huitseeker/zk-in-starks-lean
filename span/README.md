# Span correspondence workflow

The ledger at `span/main.lea` follows V2 of *Adding Zero-Knowledge to
Small-Field STARKs*. Git ignores both `paper/v2/` and the original ePrint
source in `paper/zk-in-starks/`.

Set `V2_REPO` to the clone URL of the manuscript repository. Use an
account with read access and run the commands from the Lean root.

```bash
set -eu
V2_CLONE=$(mktemp -d)/manuscript
git clone --no-checkout "$V2_REPO" "$V2_CLONE"
git -C "$V2_CLONE" checkout --detach 46ed3200b361eea9f964b80d44febc9551da71ad
test "$(git -C "$V2_CLONE" rev-parse HEAD:paper/main.tex)" = 86ce850892adbc3b1c32ff45007083b1d8a4e872
test "$(git -C "$V2_CLONE" rev-parse HEAD:paper/SNARKs.bib)" = 61d226b8b4b57e5b73afe2db51171a154a616ee9
test "$(git -C "$V2_CLONE" rev-parse HEAD:paper/main.pdf)" = 943f1971de88b3ee731aecebd1b66dfec87e03a7
mkdir -p paper
mkdir paper/v2
cp -R "$V2_CLONE/paper/." paper/v2/
export PAPER_TEX="$PWD/paper/v2/main.tex"
git check-ignore -v "$PAPER_TEX"
```

The generator checks the TeX and bibliography blob IDs before use.
Span writes diagnostics under `build/span/`. The tracked chapter
`ZkStarksCompare/Literate.lean` includes manuscript excerpts. Clear
those excerpts for release before sharing the chapter or site.

## Coverage statuses

Every live LaTeX label appears in exactly one ledger entry. Important
unlabelled claims use a `paper_anchor` and `paper_offset` to place them in the
paper's reading order.

- `checked` entries name Lean declarations that compile in the generated
  chapter.
- `documented` entries cover explanatory text or cost analysis and give a
  reason for having no Lean theorem.
- `gap` entries describe a missing formal result and include a tracking
- `excluded` entries describe material outside the model and explain why.
  reason for exclusion.

Only `checked` entries count as formalized coverage. Section containers and
documented analysis remain visible in the generated table of contents.

## Validation and regeneration

Install [the local prerequisites](../README.md#build-and-verification).
Build the library before probing declarations.

```bash
lake --wfail build ZkStarks
python3 scripts/generate_verso_comparison.py --validate-only
python3 scripts/test_generate_verso_comparison.py
```

Regenerate the Span artifacts and the Verso chapter.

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
test -f "$PAPER_TEX"
scripts/check.sh --site-output build/verso-comparison
```
