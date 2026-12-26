#!/usr/bin/env bash
# Run after lake build. The printed examples are NOT used by the proof.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd -- "$here/.."
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lake_path"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lean --version
echo 'Compiling TwoGenerate'
lean -DautoImplicit=false -R "$here" -o "$out/TwoGenerate.olean" \
  "$here/TwoGenerate.lean" | tee "$out/evaluation.log"
leanchecker --verbose TwoGenerate
for name in generated optimal computed_table computed_wiring; do
  grep -Fxq "'AKS701.Second.Exhaustive.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/evaluation.log"
done
echo 'Compiling FaceGenerate'
lean -DautoImplicit=false -R "$here" -o "$out/FaceGenerate.olean" \
  "$here/FaceGenerate.lean" | tee "$out/face.log"
leanchecker --verbose FaceGenerate
for name in computed_table computed_wiring; do
  grep -Fxq "'AKS701.Separated.Exhaustive.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/face.log"
done
if grep -Eq 'sorryAx|: error:|declaration uses .*sorry' "$out"/*.log; then
  echo 'Unexpected dependency or error' >&2
  exit 1
fi
python3 -B research/check_generated.py "$out/evaluation.log"
echo 'PASS: the generator and separated table compiled and replayed over imports; six standard axiom reports.'
