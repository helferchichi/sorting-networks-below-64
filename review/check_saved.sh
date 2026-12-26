#!/usr/bin/env bash
# Integrity and report checks, using only files in the distributed archive.
# This reads saved evidence. Re-run Lean to verify the proofs themselves.
set -euo pipefail
export LC_ALL=C
cd -- "$(dirname -- "$0")/.."
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS | awk '!/: OK$/'
else
  shasum -a 256 -c SHA256SUMS | awk '!/: OK$/'
fi
echo "PASS: all $(wc -l < SHA256SUMS | tr -d ' ') files in SHA256SUMS match."
bash review/check_project.sh
bash review/check_axioms.sh < logs/verify-final.log
bash review/check_axioms.sh --fine < logs/fine-verify.log
bash review/check_axioms.sh --two < logs/two-verify.log
bash review/check_axioms.sh --face < logs/face-verify.log
awk '
/depends on axioms:/ {
  if (++seen[$1] > 1) { print "Duplicate across reports:", $1; bad=1 }
  if ($0 ~ /\[propext\]$/) small++
  else if ($0 ~ /\[propext, Classical.choice, Quot.sound\]$/) standard++
  else bad=1
}
END {
  if (bad || small != 4 || standard != 759) exit 1
  print "PASS: 763 distinct declarations; four propext-only, 759 standard."
}' logs/verify-final.log logs/fine-verify.log logs/two-verify.log logs/face-verify.log
grep -Fxq 'Inspection exit status: 0' logs/verify-final.log
grep -Fxq 'Inspection exit status: 0' logs/fine-verify.log
grep -Fxq 'VerifyTwo exit: 0' logs/two-verify.log
grep -Fxq 'Build completed successfully (3660 jobs).' logs/two-build.log
grep -Fxq 'All targets up-to-date (3660 jobs).' logs/two-rehash.log
grep -Fxq 'PASS: all 25 two-step modules, including the 33 guards in TwoAudit, and the package root recompiled.' logs/two-rebuild.log
grep -Fxq 'replaying AKS701.TwoAudit with --fresh' logs/two-replay.log
grep -Fxq 'Full replay exit: 0' logs/two-replay.log
grep -Fxq 'Two specification check exit: 0' logs/two-review.log
grep -Fxq 'PASS: 20 foundational modules, 3 upstream review files and the license match the pinned Git blobs.' logs/two-blobs.log
[[ $(grep -c ': FAILED$' logs/two-strict.log) == 1 ]]
grep -Fxq 'scripts/tickets: FAILED' logs/two-strict.log
echo 'NOTE: the separate upstream fingerprint test failed on scripts/tickets, as disclosed in the README.'
for m in TwoLimit TwoExample TwoTight; do grep -Fxq "replaying $m" logs/two-limit.log; done
grep -Fxq 'replaying TwoGenerate' logs/two-generator.log
for f in logs/two-{rehash,rebuild,limit,generator,numbers}.log; do
  grep -Fxq 'Exit status: 0' "$f"
done
for name in Limit.actual Limit.actual_short Limit.price_floor Limit.actual_floor \
            Limit.floor_interval Limit.remaining Example.separation \
            Tight.actual Tight.charged_rate Tight.zero_rate Tight.charged_price \
            Tight.zero_price Tight.charged_saving Tight.zero_saving; do
  grep -Fxq "'AKS701.Second.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" logs/two-limit.log
done
for name in generated optimal computed_table computed_wiring; do
  grep -Fxq "'AKS701.Second.Exhaustive.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" logs/two-generator.log
done
[[ $(grep -c 'depends on axioms:' logs/two-limit.log) == 14 ]]
[[ $(grep -c 'depends on axioms:' logs/two-generator.log) == 4 ]]
grep -Fxq 'PASS: three analyses compiled and replayed over imports; fourteen standard axiom reports.' logs/two-limit.log
grep -Fxq 'PASS: literal layers at widths 1 to 4 sort all binary inputs and permutations.' logs/two-generator.log
grep -Fxq 'PASS: the generator compiled and replayed over imports; four standard axiom reports.' logs/two-generator.log
python3 -B research/check_generated.py logs/two-generator.log
echo 'PASS: 14 analysis reports and 4 generator reports; supplementary replays and printed layers.'
grep -Fxq 'PASS: original compression, ordering, and two-step data agree.' logs/two-numbers.log
grep -Fxq 'PASS: 12 guide rows, 12 Lean rows, 24 schedules and all first cells agree.' logs/two-numbers.log
grep -Fxq 'PASS: 14 contiguous closed intervals from 730 to 210000 and 28 endpoint inequalities.' logs/two-numbers.log
grep -Fxq 'PASS: all twelve two-step schedule searches reproduce the printed choices.' logs/two-numbers.log
grep -Fxq 'PASS: all requested arithmetic and table checks. The sorting theorem requires Lean.' logs/two-numbers.log
echo 'PASS: historical two-step build, rehash, targeted rebuild, replay, specification and numerical checks.'

# The initial resource-limited run and the later attempt have separate logs.
grep -Fxq 'Build completed successfully (117 jobs).' logs/face-data-build.log
grep -Fxq 'Build completed successfully (3674 jobs).' logs/face-audit-build.log
grep -Fxq 'Build completed successfully (3676 jobs).' logs/face-build.log
grep -Fxq 'All targets up-to-date (3676 jobs).' logs/face-rehash.log
grep -Fxq 'Exit status: 137' logs/face-rebuild-concurrent.log
grep -Fxq 'Dependencies: 222 earlier project modules, plus external packages.' logs/face-rebuild.log
[[ $(grep -c '^Compiling AKS701\.Face' logs/face-rebuild.log) == 16 ]]
grep -Fxq 'PASS: all 16 separated-support modules, including the 36 guards in FaceAudit, and the package root recompiled.' logs/face-rebuild.log
grep -Fxq 'replaying AKS701.FaceAudit with --fresh' logs/face-replay.log
grep -Fxq 'Full replay exit: 0' logs/face-replay.log
grep -Fxq '++ exit 0' logs/face-replay.log
grep -Fxq '+++ /usr/bin/clear_console -q' logs/face-replay.log
grep -Fxq 'Control only, no Lean processes. true returned: 0' logs/face-logout-control.log
grep -Fxq '+++ /usr/bin/clear_console -q' logs/face-logout-control.log
grep -Fxq 'Outer exit status: 1' logs/face-logout-control.log
echo 'NOTE: Lean replay returned 0; the login-shell logout hook returned 1 even with true alone.'
for f in logs/face-{build,rehash,rebuild,review,verify,limit,generator,numbers}.log; do
  grep -Fxq 'Exit status: 0' "$f"
done
for f in logs/face-{build,rehash,rebuild,replay,review,verify,limit,generator,numbers}.log; do
  if grep -Eq 'sorryAx|declaration uses .*sorry|(^|: )error:|: FAILED$|^Exit status: [1-9]' "$f"; then
    echo "Unexpected failure or dependency in $f" >&2
    exit 1
  fi
done
grep -Fxq 'PASS: local BoundSpec and NetSpec checks for the separated-support formula and 63868072131/1000000000; fixed and zero-intercept bounds at 63.9, 63.95, 64, 65 and 66.' logs/face-review.log
grep -Fxq 'PASS: 20 foundational modules, 3 upstream review files and the license match the pinned Git blobs.' logs/face-blobs.log
[[ $(grep -c '^Identical: ' logs/face-blobs.log) == 24 ]]
grep -Fxq '21b1b317ffe0744f9f4bd3c72c629ab78d5b63096cd2bb58f50e1161ae03fb7d  scripts/tickets' logs/face-blobs.log
grep -Fxq 'a4471ac5c0eedd60a9ca3bf80c73ea5bbe1f0e28cdba036d7f7602c35cdf87f1  -' logs/face-blobs.log
echo 'PASS: separated build, rehash, successful retry of targeted rebuild, fresh replay, specification and Git-blob reports.'

# Match each supplementary axiom report to the commands in the listed sources.
supplement() {
  local count=$1 transcript=$2
  shift 2
  awk -v goal="$count" -v q="'" -v report="$transcript" '
    FILENAME != report {
      if (FNR == 1) ns=""
      if ($1 == "namespace") ns=$2 "."
      if ($1 == "#print" && $2 == "axioms") {
        name=($3 ~ /[.]/ ? $3 : ns $3)
        asked[q name q]++
      }
      next
    }
    /depends on axioms:|does not depend on any axioms/ {
      if (asked[$1] != 1 || ++seen[$1] != 1) bad=1
      if ($0 != $1 " depends on axioms: [propext, Classical.choice, Quot.sound]") bad=1
      n++
    }
    END {
      for (key in asked) if (seen[key] != 1) bad=1
      if (bad || n != goal) { print "FAIL: supplementary reports in " report; exit 1 }
      print "PASS: " n " named standard axiom reports in " report "."
    }' "$@" "$transcript"
}
# The upstream Axioms file uses #guard_msgs, whose messages are not printed.
supplement 27 logs/face-review.log review/Audit.lean
supplement 30 logs/face-limit.log review/{TwoLimit,TwoExample,TwoTight,Shared,FaceLimit,FaceTight}.lean
supplement 6 logs/face-generator.log review/{TwoGenerate,FaceGenerate}.lean
for m in TwoLimit TwoExample TwoTight Shared FaceLimit FaceTight; do
  grep -Fxq "replaying $m" logs/face-limit.log
done
for m in TwoGenerate FaceGenerate; do grep -Fxq "replaying $m" logs/face-generator.log; done
grep -Fxq 'PASS: six analyses compiled and replayed over imports; thirty standard axiom reports.' logs/face-limit.log
grep -Fxq 'PASS: the generator and separated table compiled and replayed over imports; six standard axiom reports.' logs/face-generator.log
python3 -B research/check_generated.py logs/face-generator.log
grep -Fxq 'PASS: original compression, ordering, two-step and separated data agree.' logs/face-numbers.log
grep -Fxq 'PASS: all 16 pairs, decay and rational prices.' logs/face-numbers.log
grep -Fxq 'PASS: 16 guide rows, 16 Lean rows, 32 schedules and all first cells agree.' logs/face-numbers.log
[[ $(grep -Fxc 'PASS: 14 contiguous closed intervals from 730 to 210000 and 28 endpoint inequalities.' logs/face-numbers.log) == 2 ]]
grep -Fxq 'PASS: shared support would need both g > 1128.015529 and g < 1128.011881.' logs/face-numbers.log
grep -Fxq 'PASS: all sixteen separated schedule searches reproduce the printed choices.' logs/face-numbers.log
grep -Fxq 'PASS: all requested arithmetic and table checks. The sorting theorem requires Lean.' logs/face-numbers.log
echo 'PASS: all stored supplementary replay and numerical checks for the separated stage.'
echo 'These are stored reports, not a new kernel check.'
