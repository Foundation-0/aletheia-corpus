set -euo pipefail
C=checks_gpu_v1_1
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
P=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
bash "$C/teardown.sh" > "$C/recovery_teardown.log" 2>&1
bash "$C/inventory_check.sh"
bash "$C/post_recovery.sh" > "$C/recheck.log" 2>&1
"$P" -I -B "$C/metrics.py" > "$C/metrics.json"
{ time "$P" -I -B "$C/cpu_probe.py" > "$C/cpu_probe.json"; } 2> "$C/cpu_probe.stderr"
