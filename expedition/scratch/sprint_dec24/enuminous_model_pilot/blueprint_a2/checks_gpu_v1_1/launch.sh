#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
P=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
C=checks_gpu_v1_1
R=[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1
EXP=[REDACTED_SECRET:unix_home_path]/Projects/expedition
GUARD="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
inventory() {
    find "$EXP" \( -type f -o -type l \) \( -iname '*.bin' -o -iname '*.pt' -o -iname '*.pth' -o -iname '*.safetensors' -o -iname '*.gguf' -o -iname '*.ckpt' -o -iname '*.onnx' \) -print | LC_ALL=C sort
}
test -f "$GUARD" && test -x "$P" || exit 1
test ! -e "$R" && test ! -L "$R" || exit 1
sha256sum -c SHA256SUMS_A2_v1_1 > "$C/manifest.before"
sha256sum -c SHA256SUMS_A2 > "$C/v1_0.manifest.before"
sha256sum -c "$C/v1_0.before.sha256" >> "$C/v1_0.manifest.before"
sha=$(cat stage1_a2_v1_1.json pilot_a2_stage1_v1_1.py | sha256sum | cut -d' ' -f1)
test "$(grep -Fc -- "$sha" "$EXP/verification/AUDIT_LOG.md")" = 1
grep -nF -- "$sha" "$EXP/verification/AUDIT_LOG.md" > "$C/preregistration.log"
inventory > "$C/weights.before"
nvidia-smi > "$C/gpu.before"
nvidia-smi --query-gpu=name,memory.used --format=csv,noheader,nounits | tee "$C/gpu.idle"
grep -q '^NVIDIA GeForce RTX 3080 Laptop GPU, ' "$C/gpu.idle"
test "$(cut -d, -f2 "$C/gpu.idle")" -lt 300
stop_sampler() {
    kill "$sampler" 2>/dev/null || true
    wait "$sampler" 2>/dev/null || true
}
nvidia-smi --query-gpu=timestamp,power.draw,memory.used,utilization.gpu,temperature.gpu --format=csv,noheader,nounits -l 1 > "$C/nvml_trace.csv" 2>"$C/nvml.stderr" &
sampler=$!
trap stop_sampler EXIT
trap 'exit 130' INT TERM
TIMEFORMAT='real %3R user %3U sys %3S'
date +%s.%N > "$C/guard.start"
set +e
{ time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
 python3 -I -B "$GUARD" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2100 -- \
 "$P" -I -B pilot_a2_stage1_v1_1.py --stage1 >"$C/stage1.stdout.log" 2>"$C/stage1.stderr"; } 2>"$C/time.log"
rc=$?
date +%s.%N > "$C/guard.end"
echo "$rc" > "$C/guard.exit"
stop_sampler
trap - EXIT INT TERM
if ((rc==0)); then
    "$P" -I -B zoo_replay_a2_v1_1.py --measured >"$C/measured.json" 2>"$C/measured.stderr" &&
    "$P" -I -B "$C/cold_reload.py" >"$C/cold_reload.json" 2>"$C/cold_reload.stderr"
    rc=$?
fi
set -e
nvidia-smi > "$C/gpu.after"
nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits > "$C/memory.after"
nvidia-smi --query-compute-apps=pid,process_name --format=csv,noheader > "$C/processes.after"
ps -C python,python3,python3.12 -o pid,comm,args | grep -E 'pilot_a2_stage1_v1_1|zoo_replay_a2_v1_1|cold_reload.py|host_resource_guard.py' > "$C/strays.after" || true
sha256sum -c SHA256SUMS_A2_v1_1 > "$C/manifest.after"
sha256sum -c SHA256SUMS_A2 > "$C/v1_0.manifest.after"
sha256sum -c "$C/v1_0.before.sha256" >> "$C/v1_0.manifest.after"
inventory > "$C/weights.after"
LC_ALL=C comm -13 "$C/weights.before" "$C/weights.after" > "$C/weights.new"
if test -d "$R"; then
    find "$R" -type f -name '*.safetensors' -print0 | sort -z | xargs -0 -r sha256sum > "$C/tensors.sha256"
fi
cat "$C/time.log" "$C/memory.after"
wc -l "$C"/{weights.before,weights.after,weights.new,processes.after,strays.after}
test "$(cat "$C/memory.after")" -lt 50
test ! -s "$C/strays.after" && test ! -s "$C/processes.after" && test ! -s "$C/weights.new" || exit 1
exit "$rc"
