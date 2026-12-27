#!/usr/bin/env bash
# Live checks: read the Lean sources and current build, not saved transcripts.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lean --version
bash review/check_project.sh
lake build
lake --rehash --no-build build
lake env lean Verify.lean     | bash review/check_axioms.sh
lake env lean VerifyFine.lean | bash review/check_axioms.sh --fine
lake env lean VerifyTwo.lean  | bash review/check_axioms.sh --two
lake env lean VerifyFace.lean | bash review/check_axioms.sh --face
lake env lean -DautoImplicit=false review/FiniteBounds.lean
echo 'PASS: seven column budgets and rounded ratios, the 985 and 949 thresholds, and five guarded axiom reports.'
bash review/check.sh
echo 'PASS: project build, rehash, four axiom audits and local specification checks.'
