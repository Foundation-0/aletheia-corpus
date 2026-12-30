set -euo pipefail
C=checks_gpu_v1_1
py=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
guard=[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py
sha256sum -c SHA256SUMS_C_v1_1
sha256sum -c "$C/recovery.sha256"
grep -F 'json.loads(raw)' "$C/stage.stderr"
test "$(cat "$C/exit.txt")" = 1
test -s "$C/teardown.log"
grep -F 'No GPU compute processes' "$C/teardown.log"
source "$C/recovery_body.sh"
