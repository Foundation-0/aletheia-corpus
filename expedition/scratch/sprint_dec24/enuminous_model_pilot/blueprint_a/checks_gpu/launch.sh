set -eu
release=[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1
test ! -e "$release" && test ! -L "$release" || exit 1
test ! -e checks_gpu/nvml.csv
grep -Fxq -- "$(tail -1 checks_gpu/preregistration.log)" ../../../../verification/AUDIT_LOG.md
sha256sum -c SHA256SUMS_A > checks_gpu/launch_hashes.log
nvidia-smi --query-gpu=timestamp,power.draw,memory.used,utilization.gpu --format=csv,noheader,nounits -l 1 >checks_gpu/nvml.csv 2>checks_gpu/nvml.err &
logger_pid=$!
stop_logger() {
  kill -TERM "$logger_pid" 2>/dev/null || true
  wait "$logger_pid" || true
}
trap stop_logger EXIT
for i in {1..100}; do test ! -s checks_gpu/nvml.csv || break; sleep 0.01; done
kill -0 "$logger_pid"
date -u -Ins >checks_gpu/guard.start
TIMEFORMAT='wall_seconds=%3R user_seconds=%3U sys_seconds=%3S'
set +e
{ time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 \
  python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
  --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2200 -- \
  [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B \
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a/pilot_a_stage1.py --stage1 >checks_gpu/guard.stdout 2>checks_gpu/guard.stderr
} 2>checks_gpu/time.log
status=$?
stop_logger
trap - EXIT
date -u -Ins >checks_gpu/guard.end
echo "$status" >checks_gpu/guard.exit
cat checks_gpu/time.log
exit "$status"
