#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repo_root"

site_output=""
if [[ ${1:-} == "--site-output" ]]; then
  if [[ $# -ne 2 ]]; then
    echo "usage: scripts/check.sh [--site-output DIRECTORY]" >&2
    exit 2
  fi
  site_output=$2
elif [[ $# -ne 0 ]]; then
  echo "usage: scripts/check.sh [--site-output DIRECTORY]" >&2
  exit 2
fi

generated_snapshot=$(mktemp "${TMPDIR:-/tmp}/zk-starks-literate.XXXXXX")
prose_list=$(mktemp "${TMPDIR:-/tmp}/zk-starks-prose.XXXXXX")
cleanup_site=false
if [[ -z $site_output ]]; then
  site_output=$(mktemp -d "${TMPDIR:-/tmp}/zk-starks-site.XXXXXX")
  cleanup_site=true
elif [[ -e $site_output ]]; then
  if [[ ! -d $site_output || -n $(find "$site_output" -mindepth 1 -print -quit) ]]; then
    echo "site output must be absent or an empty directory: $site_output" >&2
    exit 2
  fi
else
  mkdir -p "$site_output"
fi

cleanup() {
  rm -f "$generated_snapshot" "$prose_list"
  if [[ $cleanup_site == true ]]; then
    rm -rf "$site_output"
  fi
}
trap cleanup EXIT

export PAPER_TEX=${PAPER_TEX:-paper/v2/main.tex}

if [[ -f $PAPER_TEX ]]; then
  echo "[1/6] Validating the paper ledger and checked Lean declarations"
  # The declaration probe imports ZkStarks, whose olean is absent in a clean checkout.
  lake --wfail build ZkStarks
  python3 scripts/generate_verso_comparison.py --validate-only
  python3 scripts/test_generate_verso_comparison.py

  echo "[2/6] Regenerating the comparison chapter"
  cp ZkStarksCompare/Literate.lean "$generated_snapshot"
  python3 scripts/generate_verso_comparison.py
  if ! cmp -s "$generated_snapshot" ZkStarksCompare/Literate.lean; then
    echo "ZkStarksCompare/Literate.lean was stale; commit the regenerated file" >&2
    diff -u "$generated_snapshot" ZkStarksCompare/Literate.lean || true
    exit 1
  fi
else
  echo "[1/6] Skipping paper validation: no LaTeX source at $PAPER_TEX"
  echo "[2/6] Skipping chapter regeneration; using checked-in ZkStarksCompare/Literate.lean"
fi

echo "[3/6] Building proofs and site tools with warnings as errors"
lake --wfail build ZkStarks ZkStarksCompare Solution generateZkStarksComparison
# The independent statements have deliberate proof holes for Comparator.
lake build Challenge ChallengeV2

echo "[4/6] Rendering the complete multi-page Verso site"
.lake/build/bin/generateZkStarksComparison \
  --output "$site_output" \
  --without-tex \
  --without-html-single \
  --with-html-multi

echo "[5/6] Checking site contents, links, assets, and responsive layout"
python3 scripts/check_site.py "$site_output/html-multi"

echo "[6/6] Checking patches and changed Markdown prose"
base_ref=${PROSE_BASE_REF:-origin/main}
if ! git rev-parse --verify "$base_ref" >/dev/null 2>&1; then
  base_ref=$(git rev-list --max-parents=0 HEAD | tail -1)
fi
git diff --check "$base_ref"
git diff --name-only "$base_ref" -- '*.md' | sort -u > "$prose_list"
if [[ -s $prose_list ]]; then
  prose_files=()
  while IFS= read -r path; do
    if [[ -f $path ]]; then
      prose_files+=("$path")
    fi
  done < "$prose_list"
  if [[ ${#prose_files[@]} -gt 0 ]]; then
    python3 scripts/check_prose.py "${prose_files[@]}"
    smell_checker=${KILL_AI_SMELL_CHECKER:-$HOME/.agents/skills/kill-ai-smell/check.py}
    if [[ -f $smell_checker ]]; then
      python3 "$smell_checker" "${prose_files[@]}"
    fi
  else
    echo "no changed Markdown files remain in the worktree"
  fi
else
  echo "no changed Markdown files"
fi

echo "strict gate passed; rendered site: $site_output/html-multi"
