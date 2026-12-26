#!/usr/bin/env bash
# Run after "lake build AKS701.FaceAudit". No source files are changed.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd -- "$root/.."
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/UpperBoundContrib"
lake_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lake_path"
for m in Spec FromCertificate Candidate Axioms; do
  echo "Compiling UpperBoundContrib.$m"
  lean -DautoImplicit=false -R "$root" \
    -o "$out/UpperBoundContrib/$m.olean" "$root/UpperBoundContrib/$m.lean"
done
lean -DautoImplicit=false -R "$root" -o "$out/Audit.olean" "$root/Audit.lean"
echo "PASS: local BoundSpec and NetSpec checks for the separated-support formula and 63868072131/1000000000; fixed and zero-intercept bounds at 63.9, 63.95, 64, 65 and 66."
