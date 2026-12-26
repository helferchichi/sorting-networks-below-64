#!/usr/bin/env bash
# Recompute the scalar and schedule arithmetic. This is not a Lean verifier.
# No network, downloads or external Python packages are required.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
case "$*" in
  '') search=0 ;;
  --search) search=1 ;;
  *) echo "Usage: bash review/check_numbers.sh [--search]" >&2; exit 2 ;;
esac
run() {
  printf '\n== python3 -B research/%s.py' "$1"
  if (( $# > 1 )); then printf ' %s' "$2"; fi
  printf ' ==\n'
  local script=$1
  shift
  python3 -B "research/$script.py" "$@"
}

python3 --version
echo 'Recomputing the four Lean data files to standard output and comparing them byte for byte.'
python3 -B research/emit_compression.py | cmp - AKS701/CertData.lean
python3 -B research/emit_ordering.py | cmp - AKS701/PolarData.lean
python3 -B research/emit_twostep.py | cmp - AKS701/TwoData.lean
python3 -B research/emit_twin.py | cmp - AKS701/FaceData.lean
echo 'PASS: original compression, ordering, two-step and separated data agree.'
for script in contraction check_ranges check_grouped check_table check_fusion \
              check_child check_child_limits check_child_table \
              check_fine check_fine_table check_branch check_twostep check_twostep_table check_tight \
              check_faces check_faces_table check_shared; do
  run "$script"
done
if (( search )); then
  for script in check_child check_fine check_fine_table check_twostep check_faces; do
    run "$script" --search
  done
fi
echo 'PASS: all requested arithmetic and table checks. The sorting theorem requires Lean.'
