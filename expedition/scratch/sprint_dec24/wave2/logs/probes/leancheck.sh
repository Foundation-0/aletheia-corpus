set -e
cd "$E"
lake build --wfail >"$W/eb" 2>&1
lake env lean Audit.lean >"$W/audit"
head -5 "$W/audit"
for module in ExactMatrix SchurEig Chirality Sos2Sat; do
  (lake env leanchecker --fresh "ExactObstructions.$module" < /dev/null >"$W/check-$module" 2>&1 && echo "$module ok" || echo "$module FAILED") &
done
wait
