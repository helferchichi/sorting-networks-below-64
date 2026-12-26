#!/usr/bin/env bash
# Sanity check for this project's one-import-per-line convention.
# This is a source inventory, not a Lean parser or verifier.
set -euo pipefail
export LC_ALL=C
cd -- "$(dirname -- "$0")/.."
awk '
function fail(s) { print "FAIL: " s > "/dev/stderr"; bad=1 }
function visit(m,    i) {
  if (m in reached) return
  if (!(m in present)) { fail("missing module " m); return }
  reached[m]=1
  for(i=1;i<=n[m];i++) visit(dep[m,i])
}
FNR==1 {
  cur=FILENAME
  gsub(/\//,".",cur); sub(/[.]lean$/,"",cur)
  present[cur]=1
  if (cur ~ /^AKS701[.]Two/) two++
  if (cur ~ /^AKS701[.]Face/) face++
  if (cur ~ /^AKS[.]/) foundation++
}
($1=="import" || ($1=="public" && $2=="import")) {
  item=($1=="import" ? $2 : $3)
  if(item ~ /^(AKS|AKS701)[.]/) dep[cur,++n[cur]]=item
}
END {
  visit("AKS701.FaceAudit")
  for (m in present) {
    count++
    if (!(m in reached)) fail("not reached from FaceAudit: " m)
  }
  if(count!=238 || face!=16 || two!=25 || foundation!=20) fail("unexpected inventory")
  if(bad) exit 1
  print "PASS: FaceAudit reaches all " count " project modules, including " face " separated, " two " original two-step and " foundation " upstream modules."
}' AKS/*/*.lean AKS701/*.lean AKS701/*/*.lean
grep -Fxq 'import AKS701.FaceAudit' AKS701.lean
[[ $(grep -c '^#guard_msgs in' AKS701/TwoAudit.lean) == 33 ]]
[[ $(grep -c '^theorem check[0-9].*decide +kernel' AKS701/TwoData.lean) == 31 ]]
[[ $(grep -c '[.]leaf ' AKS701/TwoData.lean) == 2407 ]]
echo 'PASS: earlier stage, 33 guards, 31 bands and 2407 leaves.'
[[ $(grep -c '^#guard_msgs in' AKS701/FaceAudit.lean) == 36 ]]
[[ $(grep -c '^theorem check[0-9].*decide +kernel' AKS701/FaceData.lean) == 31 ]]
[[ $(grep -c '[.]leaf ' AKS701/FaceData.lean) == 2047 ]]
[[ $(grep -c '[.]pair ' AKS701/FaceData.lean) == 1246 ]]
echo 'PASS: root, 36 guards, 31 bands and 3293 leaves (1246 with two witnesses).'
