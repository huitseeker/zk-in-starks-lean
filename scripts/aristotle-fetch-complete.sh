#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SUBMISSIONS_FILE="${ARISTOTLE_SUBMISSIONS_FILE:-$ROOT_DIR/ARISTOTLE_SUBMISSIONS.md}"
RESULTS_DIR="${ARISTOTLE_RESULTS_DIR:-$ROOT_DIR/aristotle-results}"
STATE_DIR="${ARISTOTLE_FETCH_STATE_DIR:-$ROOT_DIR/.aristotle-fetch}"
POLL_SECONDS="${ARISTOTLE_POLL_SECONDS:-300}"
PYTHON_VENV="${ARISTOTLE_VENV:-$HOME/.venv}"

mkdir -p "$RESULTS_DIR" "$STATE_DIR"

if [[ ! -x "$PYTHON_VENV/bin/aristotle" ]]; then
  echo "error: Aristotle CLI not found in $PYTHON_VENV/bin/aristotle" >&2
  exit 1
fi

if [[ -z "${ARISTOTLE_API_KEY:-}" ]]; then
  echo "error: ARISTOTLE_API_KEY is not set" >&2
  exit 1
fi

IDS=()
if [[ "$#" -gt 0 ]]; then
  IDS=("$@")
elif [[ -f "$SUBMISSIONS_FILE" ]]; then
  while IFS= read -r project_id; do
    [[ -n "$project_id" ]] && IDS+=("$project_id")
  done < <(rg -o '[0-9a-f]{8}-[0-9a-f-]{27}' "$SUBMISSIONS_FILE" | sort -u)
fi

if [[ "${#IDS[@]}" -eq 0 ]]; then
  echo "error: no Aristotle project IDs found" >&2
  exit 1
fi

fetch_result() {
  local project_id="$1"
  local destination="$RESULTS_DIR/$project_id"
  local marker="$STATE_DIR/$project_id.done"

  if [[ -f "$marker" ]]; then
    return 0
  fi

  mkdir -p "$destination"
  echo "[$(date '+%Y-%m-%d %H:%M:%S %Z')] fetching result for $project_id"
  "$PYTHON_VENV/bin/aristotle" result "$project_id" --destination "$destination"
  touch "$marker"
}

status_for_id() {
  local project_id="$1"
  "$PYTHON_VENV/bin/aristotle" list | awk -v id="$project_id" '$1 == id { print $2; exit }'
}

echo "tracking ${#IDS[@]} Aristotle submission(s)"
printf 'ids: %s\n' "${IDS[*]}"

while true; do
  any_pending=0
  for project_id in "${IDS[@]}"; do
    marker="$STATE_DIR/$project_id.done"
    if [[ -f "$marker" ]]; then
      continue
    fi

    status="$(status_for_id "$project_id")"
    status="${status:-UNKNOWN}"
    echo "[$(date '+%Y-%m-%d %H:%M:%S %Z')] $project_id $status"

    case "$status" in
      COMPLETE)
        fetch_result "$project_id"
        ;;
      FAILED|CANCELLED)
        touch "$STATE_DIR/$project_id.$(echo "$status" | tr '[:upper:]' '[:lower:]')"
        ;;
      *)
        any_pending=1
        ;;
    esac
  done

  if [[ "$any_pending" -eq 0 ]]; then
    echo "all tracked Aristotle submissions are terminal; exiting"
    exit 0
  fi

  sleep "$POLL_SECONDS"
done
