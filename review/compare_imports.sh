#!/usr/bin/env bash
# Compare the files used in the proof against pinned Git object contents.
# The worktree need not be populated. Do not fetch missing blobs.
set -euo pipefail
export GIT_NO_LAZY_FETCH=1
pin=6ac53d34ba032c960a82e66a4ba50eb5276273fd
if [[ $# -ne 1 ]]; then
  echo "Usage: bash review/compare_imports.sh /path/to/sorting-network" >&2
  exit 2
fi
up=$(cd -- "$1" && pwd -P)
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
cd -- "$root"
[[ "$(git -C "$up" rev-parse --verify "$pin^{commit}")" = "$pin" ]]
echo "Comparing blob contents at $pin, not the upstream working tree."
compare() {
  git -C "$up" cat-file blob "$pin:$2" | cmp -- "$1" -
  echo "Identical: $1"
}
count=0
for f in AKS/*/*.lean; do
  compare "$f" "upper-bound/best/$f"
  count=$((count+1))
done
[[ "$count" -eq 20 ]] || { echo "Expected 20 AKS modules; got $count" >&2; exit 1; }
for f in Spec FromCertificate Axioms; do
  compare "review/UpperBoundContrib/$f.lean" "upper-bound/contributions/UpperBoundContrib/$f.lean"
done
compare AKS/LICENSE LICENSE
echo "PASS: 20 foundational modules, 3 upstream review files and the license match the pinned Git blobs."
