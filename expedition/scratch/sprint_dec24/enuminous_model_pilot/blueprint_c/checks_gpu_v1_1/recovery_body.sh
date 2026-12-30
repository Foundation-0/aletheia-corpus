nvidia-smi --query-gpu=timestamp,power.draw,memory.used,utilization.gpu --format=csv,noheader,nounits -l 1 > "$C/recovery_nvml.csv" 2> "$C/recovery_nvml.err" &
logger=$!
stop_nvml() { kill "$logger" 2>/dev/null || true; wait "$logger" || true; }
trap stop_nvml EXIT
date -u -Ins > "$C/recovery_start.utc"
set +e
{ time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
 "$py" -I -B "$guard" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2100 -- \
 "$py" -I -B "$PWD/checks_gpu_v1_1/recover.py" > "$C/recovery_stage.stdout" 2> "$C/recovery_stage.stderr"
} 2> "$C/recovery_wall.log"
rc=$?
stop_nvml
trap - EXIT
date -u -Ins > "$C/recovery_end.utc"
echo "$rc" > "$C/recovery_exit.txt"
cat "$C/recovery_wall.log"
exit "$rc"
