#!/usr/bin/env bash
# Download only the Mathlib roots imported here and their transitive dependencies.
# The project itself is built from sources, not restored from an Actions cache.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
export LC_ALL=C
roots=$(awk '
  $1 == "import" && $2 ~ /^Mathlib[.]/ { print $2 }
  $1 == "public" && $2 == "import" && $3 ~ /^Mathlib[.]/ { print $3 }
' AKS/*/*.lean AKS701.lean AKS701/*.lean AKS701/*/*.lean Verify*.lean \
  review/*.lean review/UpperBoundContrib/*.lean | sort -u)
[[ -n "$roots" ]] || { echo "No Mathlib imports found." >&2; exit 1; }
case "$*" in
  --list) printf '%s\n' "$roots"; exit 0 ;;
  '') ;;
  *) echo "Usage: bash review/cache.sh [--list]" >&2; exit 2 ;;
esac
modules=()
while IFS= read -r mod; do modules+=("$mod"); done <<< "$roots"
export MATHLIB_NO_CACHE_ON_UPDATE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake exe cache get "${modules[@]}"
