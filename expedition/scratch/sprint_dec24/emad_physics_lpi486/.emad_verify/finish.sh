set -e
source /tmp/lpi486.NFs9Ca/env
source .lake/stage.env
v=../.emad_verify
report=../EMAD_PR_STAGE_REPORT.md
while kill -0 2692514 2>/dev/null; do sleep 5; done
if ! grep -q '^failures set()' .lake/rebuild.log; then
 python .lake/constrained.py >> .lake/rebuild.log
fi
{
 echo
 echo '### Module build results'
 echo
 echo '```text'
 grep -E '^(Limits |Derivations\.(ClockProjection|Alike) |Physics.Cascade.EightCurrent |failures )| [1-9-][0-9]* [0-9]+$' .lake/rebuild.log || true
 echo '```'
} >> "$report"
if ! git diff | cmp -s - ../EMAD_PR_PATCH.diff; then
 echo 'Worktree diff changed. Verification of the exported snapshot stopped.' >> "$report"; exit 1
fi
bash "$v/run.sh" Audit Checks Replay > "$v/final.timings"
{
 echo
 echo '### Final runs'
 echo
 echo '```text'
 cat "$v/final.timings"
 for f in Audit Checks Replay; do
  echo "$f"
  tail -25 "$v/$f.out"
 done
 echo '```'
} >> "$report"
if [ "$(grep -c ' 0 [0-9]* ms$' "$v/final.timings")" = 3 ] && [ "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$v/Audit.out")" = 19 ] && tail -1 .lake/rebuild.log |grep -q '^failures set()'; then
 sed -i '3c**Integrated builds, axiom audit, Checks and kernel replay passed.**' "$report"
else
 sed -i '3c**Integrated verification incomplete. See final runs below.**' "$report"
 exit 1
fi
