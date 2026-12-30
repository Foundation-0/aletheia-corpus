set -euo pipefail
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
P=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
C=checks_gpu_v1_1
O=[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1-v1_1
test "$(cat "$C/recovery_exit.txt")" = 0
sha256sum -c SHA256SUMS_C
sha256sum -c "$C/legacy.sha256"
sha256sum -c SHA256SUMS_C_v1_1
sha256sum "$O"/* > "$C/artifacts.sha256"
"$P" -I -B "$C/zoo_replay_c_v1_1.py" --measured > "$C/measured.json" 2>"$C/measured.stderr"
sha256sum "$C/measured.json"
"$P" -I -B "$C/cold.py" > "$C/cold_reload.json" 2>"$C/cold.stderr"
sha256sum "$C/cold_reload.json"
