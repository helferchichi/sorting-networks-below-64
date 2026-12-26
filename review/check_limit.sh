#!/usr/bin/env bash
# Six supplementary analyses, independent of the sorting proof.
# After lake build, replay each file's new declarations over its imports.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd -- "$here/.."
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lake_path"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lean --version
for m in TwoLimit TwoExample TwoTight Shared FaceLimit FaceTight; do
  echo "Compiling $m"
  lean -DautoImplicit=false -R "$here" -o "$out/$m.olean" "$here/$m.lean" | tee "$out/$m.log"
  leanchecker --verbose "$m"
done
for name in Limit.actual Limit.actual_short Limit.price_floor Limit.actual_floor \
            Limit.floor_interval Limit.remaining Example.separation \
            Tight.actual Tight.charged_rate Tight.zero_rate Tight.charged_price \
            Tight.zero_price Tight.charged_saving Tight.zero_saving; do
  grep -Fxq "'AKS701.Second.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/Two*.log
done
for name in Shared.shared_before Shared.lower_price Shared.upper_price Shared.shared_rate \
            Shared.common_price Limit.actual Limit.actual_short Limit.price_floor Limit.actual_floor \
            Limit.floor_interval Limit.remaining Diagnostic.separation Diagnostic.common_gap \
            Diagnostic.actual Diagnostic.charged_saving Diagnostic.zero_saving; do
  grep -Fxq "'AKS701.Separated.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/Shared.log "$out"/Face*.log
done
[[ $(grep -h 'depends on axioms:' "$out"/*.log | wc -l) == 30 ]]
if grep -Eq 'sorryAx|: error:|declaration uses .*sorry' "$out"/*.log; then
  echo 'Unexpected dependency or error' >&2
  exit 1
fi
echo 'PASS: six analyses compiled and replayed over imports; thirty standard axiom reports.'
