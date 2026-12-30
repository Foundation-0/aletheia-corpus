set -euo pipefail
C=checks_gpu_v1_1
audit=[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md
out=[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1-v1_1
py=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
guard=[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py
{
date -u -Ins
test -x "$py" && test -f "$guard"
sha256sum -c SHA256SUMS_C
sha256sum -c "$C/legacy.sha256"
echo '9a4193c3cbb2143a95816123d3e37b3ebf3b2ea6dee98aa3c43f86161cbda67e  SHA256SUMS_C_v1_1' | sha256sum -c
sha256sum -c SHA256SUMS_C_v1_1
test "$(cat stage1_c.json pilot_c_stage1.py stage1_runtime.py | sha256sum)" = '5629ae56154372f227dddb40101ee63ce659d00d9ee95c7b3133ebd1c46b6596  -'
test "$(cat stage1_c_v1_1.json pilot_c_stage1_v1_1.py stage1_runtime_v1_1.py | sha256sum)" = '0f4e319458bef89ca3445cf9e4e3e0c7389aad2aaf72651ae5e97792597c8acd  -'
grep -Fx 'R4 full payload 3/3 and Zoo fixtures 3/3 PASS' "$C/r4.log"
test ! -e "$out"
test ! -L "$out"
echo "absent $out"
test -s "$C/before.nul"
test -s "$audit"
if grep -Fq 'Blueprint C v1.1 Stage 1 preregistered' "$audit"; then exit 2; fi
printf '\n- **%s | LPI-420 · Blueprint C v1.1 Stage 1 preregistered · READY_FOR_STAGE1_GPU.** ' "$(date -u +%FT%TZ)" > "$C/preregistration.md"
cat >> "$C/preregistration.md" <<'ROW'
`scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/`. SHA-256 config `a2471b9c6ae7951019635dc90fea0b782e66548f2cbb2742dc086decf22472a0`, runner `0e42698430bb5707605a093723e30de0dba6807aadac8847e0c4ad5109a5991f`, runtime `73d0886f3b531bf206a1efa24d58a47795e5a45525463cc16f66ad69097f890c`, Zoo `8b58ff8e0bee88d0c8b21afc3f146ac88e4d640a23b9342f6263ca9c45ba4955`, raw config + runner `c73a1ab111493c1246fd7287de41bc131f90b7e72cfa670f6479a7403b519d0e`, raw config + runner + runtime `0f4e319458bef89ca3445cf9e4e3e0c7389aad2aaf72651ae5e97792597c8acd`, SHA256SUMS_C_v1_1 `9a4193c3cbb2143a95816123d3e37b3ebf3b2ea6dee98aa3c43f86161cbda67e`. CPU full-byte pin `135922caef64e81e52af88ede8b7c3ddaa9d6da220a9737fb3065275dbfb4330`, Xet ID recorded separately. R4 dry run and Post156 fixtures 3/3 each, zero overlap. Same 64+64 proposals, three locked 96-row studies and all v1.0 gates. Fixed θ = 0 and BF16 reference diagnostics excluded from six comparisons. GPU decision pending.
ROW
cat "$C/preregistration.md" >> "$audit"
grep -nF 'Blueprint C v1.1 Stage 1 preregistered' "$audit"
date -u -Ins
nvidia-smi
nvidia-smi --query-gpu=name,memory.used,utilization.gpu --format=csv
test -z "$(nvidia-smi --query-compute-apps=pid --format=csv,noheader)"
} > "$C/preflight.log" 2>&1
tail -22 "$C/preflight.log"
nvidia-smi --query-gpu=timestamp,power.draw,memory.used,utilization.gpu --format=csv,noheader,nounits -l 1 > "$C/nvml.csv" 2> "$C/nvml.err" &
logger=$!
stop_nvml() { kill "$logger" 2>/dev/null || true; wait "$logger" || true; }
trap stop_nvml EXIT
date -u -Ins > "$C/start.utc"
set +e
{ time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
 "$py" -I -B "$guard" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2100 -- \
 "$py" -I -B "$PWD/pilot_c_stage1_v1_1.py" --stage1 > "$C/stage.stdout" 2> "$C/stage.stderr"
} 2> "$C/wall.log"
rc=$?
stop_nvml
trap - EXIT
date -u -Ins > "$C/end.utc"
echo "$rc" > "$C/exit.txt"
cat "$C/wall.log"
exit "$rc"
