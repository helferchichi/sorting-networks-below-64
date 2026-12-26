#!/usr/bin/env bash
# Optional. Argument: repository root of a separate checkout or unpacked
# snapshot of VarunVejalla/sorting-network at the pinned revision.
# No network access or changes to either source tree are made here.
set -euo pipefail
pin=6ac53d34ba032c960a82e66a4ba50eb5276273fd
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
if [[ $# -ne 1 ]]; then
  echo "Usage: bash review/compare_upstream.sh /path/to/sorting-network" >&2
  exit 2
fi
up=$(cd -- "$1" && pwd -P)
echo "Expected upstream revision: $pin"
if [[ -e "$up/.git" ]]; then
  actual=$(git -C "$up" rev-parse HEAD)
  [[ "$actual" == "$pin" ]] || { echo "unexpected git revision: $actual" >&2; exit 1; }
  echo "Git HEAD matches."
else
  echo "Snapshot without Git metadata: checking bytes, not Git ancestry."
fi
cd -- "$up"
sha256sum -c upper-bound/TRUSTED.sha256
cd -- "$root"
count=0
for f in AKS/*/*.lean; do
  cmp -- "$f" "$up/upper-bound/best/$f"
  printf 'Identical: %s\n' "$f"
  count=$((count+1))
done
[[ "$count" -eq 20 ]] || { echo "expected 20 AKS modules; got $count" >&2; exit 1; }
for f in Spec FromCertificate Axioms; do
  cmp -- "review/UpperBoundContrib/$f.lean" "$up/upper-bound/contributions/UpperBoundContrib/$f.lean"
  printf 'Identical: UpperBoundContrib/%s.lean\n' "$f"
done
echo "PASS: upstream fingerprint list, 20 foundational Lean modules and 3 review modules."
