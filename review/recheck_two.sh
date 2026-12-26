#!/usr/bin/env bash
# Optional, after lake build. Compile only the two-step stage from sources in
# a temporary tree. Reuse the earlier modules, not the final-stage objects.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
project=$(pwd -P)
previous=$(cd .lake/build/lib/lean && pwd -P)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
work=$(cd "$work" && pwd -P)
mkdir -p "$work/source/AKS701" "$work/objects/AKS701"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lean --version

# Eliminate the project's entire build directory from the import path.
# Keep the toolchain and dependencies, resolving relative entries now.
external=$(lake env printenv LEAN_PATH)
IFS=: read -r -a paths <<< "$external"
search="$work/objects"
removed=0
for path in "${paths[@]}"; do
  [[ -n "$path" && -d "$path" ]] || continue
  path=$(cd "$path" && pwd -P)
  if [[ "$path" == "$previous" ]]; then removed=1; continue; fi
  if [[ -e "$path/AKS701" || -e "$path/AKS701.olean" || -e "$path/AKS" ]]; then
    echo "Unexpected extra local library on LEAN_PATH: $path" >&2
    exit 1
  fi
  search="$search:$path"
done
[[ "$removed" == 1 ]] || { echo "Project library not found on LEAN_PATH" >&2; exit 1; }

# Expose artifacts only for the earlier modules that have sources here.
earlier=0
last=0
for file in AKS/*/*.lean AKS701/*.lean AKS701/*/*.lean; do
  stem=${file%.lean}
  case "$stem" in
    AKS701/Face*) continue ;;
    AKS701/Two*)
      cp -p -- "$file" "$work/source/$file"
      last=$((last+1))
      ;;
    *)
      [[ -f "$previous/$stem.olean" ]] || { echo "Missing dependency: $stem" >&2; exit 1; }
      mkdir -p "$work/objects/${stem%/*}"
      for ext in olean olean.private olean.server ir; do
        if [[ -f "$previous/$stem.$ext" ]]; then
          ln -s "$previous/$stem.$ext" "$work/objects/$stem.$ext"
        fi
      done
      earlier=$((earlier+1))
      ;;
  esac
done
[[ "$earlier" == 197 && "$last" == 25 ]]
cp -p -- lean-toolchain "$work/source/"
cp -p -- review/TwoRoot.lean "$work/source/AKS701.lean"
echo "Dependencies: $earlier earlier project modules, plus external packages."
echo "Building $last two-step modules and the root with no access through LEAN_PATH to the original project build."
export LEAN_PATH="$search"
cd "$work/source"
modules=(TwoLaw TwoSwaps TwoOrbit TwoCanonical TwoShare TwoMass
         TwoContract TwoCharge TwoPotential
         TwoDefs TwoData TwoTools TwoInterp TwoPlane TwoCorner TwoEdge TwoCover
         TwoPrice TwoClock TwoPacket TwoLayers TwoRate TwoBounds TwoEnvelope TwoAudit)
[[ "$last" == "${#modules[@]}" ]]
for module in "${modules[@]}"; do
  echo "Compiling AKS701.$module"
  [[ -f "AKS701/$module.lean" && ! -e "$work/objects/AKS701/$module.olean" ]]
  lean -DautoImplicit=false -R . -o "$work/objects/AKS701/$module.olean" "AKS701/$module.lean"
  cmp -- "$project/AKS701/$module.lean" "AKS701/$module.lean"
done
echo 'Compiling AKS701'
lean -DautoImplicit=false -R . -o "$work/objects/AKS701.olean" AKS701.lean
cmp -- "$project/review/TwoRoot.lean" AKS701.lean
echo 'PASS: all 25 two-step modules, including the 33 guards in TwoAudit, and the earlier package root recompiled.'
