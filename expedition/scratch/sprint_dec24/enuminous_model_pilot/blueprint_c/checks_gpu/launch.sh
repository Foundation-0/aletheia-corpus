set -euo pipefail
audit=[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md
root=[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1
{
date -u -Ins
sha256sum -c SHA256SUMS_C
sha256sum stage1_c.json pilot_c_stage1.py stage1_runtime.py
sha256sum -c <<'PINS'
a4063807f7cb938eb8e2a23fc6bb967a18c1e950080a17aeedc3f9376b1ec396  stage1_c.json
b31507d54bfd029c0e631eb61e3f5b7d21918c41570f48e2f02dd46ef9fe7e3b  pilot_c_stage1.py
eb9acad006d7b357cce924a76035707fd8a2ced3aa3e4854338d1ab107ed3631  stage1_runtime.py
PINS
digest=$(cat stage1_c.json pilot_c_stage1.py stage1_runtime.py | sha256sum)
echo "$digest"
test "$digest" = "5629ae56154372f227dddb40101ee63ce659d00d9ee95c7b3133ebd1c46b6596  -"
test ! -e "$root"
test ! -L "$root"
echo "absent $root"
bash checks_gpu/inventory.sh before
nvidia-smi
nvidia-smi --query-gpu=name,memory.used,utilization.gpu --format=csv
test -z "$(nvidia-smi --query-compute-apps=pid --format=csv,noheader)"
row=$(sed -n 's/^> \(- \*\*LPI-420 · Blueprint C Stage 1 preregistered.*\)$/\1/p' BLUEPRINT_C_SCAFFOLD_REPORT.md)
test -n "$row"
test -f "$audit"
if grep -Fq 'Blueprint C Stage 1 preregistered' "$audit"; then exit 2; fi
printf '\n%s\n' "$row" >> "$audit"
date -u -Ins
grep -nFx -- "$row" "$audit"
} > checks_gpu/preflight.log 2>&1
cat checks_gpu/preflight.log
nvidia-smi --query-gpu=timestamp,power.draw,memory.used,utilization.gpu --format=csv,noheader,nounits -l 1 >checks_gpu/nvml.csv 2>checks_gpu/nvml.err &
logger_pid=$!
stop_logger() { kill "$logger_pid" 2>/dev/null || true; wait "$logger_pid" || true; }
trap stop_logger EXIT
date -u -Ins > checks_gpu/start.utc
set +e
{ time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 \
  python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
  --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2200 -- \
  [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B \
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/pilot_c_stage1.py --stage1 >checks_gpu/stage.stdout 2>checks_gpu/stage.stderr
} 2> checks_gpu/wall.log
rc=$?
stop_logger
trap - EXIT
date -u -Ins > checks_gpu/end.utc
echo "$rc" > checks_gpu/exit.txt
cat checks_gpu/wall.log
exit "$rc"
