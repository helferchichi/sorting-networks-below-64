#!/usr/bin/env bash
# Read the output of "lake env lean Verify.lean" on standard input.
# With --fine, use "lake env lean VerifyFine.lean" instead.
# With --two, use "lake env lean VerifyTwo.lean" instead.
# With --face, use "lake env lean VerifyFace.lean" instead.
# This is a consistency check on the report, not a replacement for Lean.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
case "${1:-}" in
  '') file=Verify.lean; reports=353; small=2 ;;
  --fine) file=VerifyFine.lean; reports=118; small=0 ;;
  --two) file=VerifyTwo.lean; reports=162; small=1 ;;
  --face) file=VerifyFace.lean; reports=130; small=1 ;;
  *) echo "Usage: bash review/check_axioms.sh [--fine | --two | --face]" >&2; exit 2 ;;
esac
LC_ALL=C awk -v file="$file" -v reports="$reports" -v smallGoal="$small" -v q="'" '
function fail(message) { print "FAIL: " message > "/dev/stderr"; failed=1 }
FILENAME == ARGV[1] {
  if ($1 == "#check") checks[q $2 q]++
  if ($1 == "#print" && $2 == "axioms") requested[q $3 q]++
  next
}
/sorryAx|declaration uses .*sorry|(^|: )error:/ { fail($0) }
/depends on axioms:|does not depend on any axioms/ {
  name=$1
  if (!(name in requested)) fail("unrequested report: " name)
  if (++seen[name] > 1) fail("duplicate report: " name)
  small=(name == q "AKS701.Law.Cert.checked" q ||
         name == q "AKS701.Law.Two.Cert.checked" q ||
         name == q "AKS701.Law.Two.Sharp.Cert.checked" q ||
         name == q "AKS701.Law.PolarCheck.checked" q)
  expected=small ? "[propext]" : "[propext, Classical.choice, Quot.sound]"
  if ($0 != name " depends on axioms: " expected) fail("unexpected dependencies: " $0)
  if (small) single++
  count++
}
END {
  for (name in checks) if (!(name in requested)) fail("not audited: " name)
  for (name in requested) {
    if (requested[name] != 1 || checks[name] != 1) fail("unpaired commands: " name)
    if (!(name in seen)) fail("missing report: " name)
  }
  if (count != reports || single+0 != smallGoal) fail("unexpected report counts in " file)
  if (failed) exit 1
  print "PASS: " count " distinct reports match " file ", including " smallGoal " propext-only certificates."
}' "$root/$file" -
