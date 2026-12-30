set -euo pipefail
test "$(cat checks_gpu/guard.exit)" = 0
d=checks_gpu
r=[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1
sha256sum "$r"/* > "$d/frozen.sha256"
cp "$r"/*.json "$d/"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
python=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
date -u -Ins
"$python" -I -B zoo_replay_a.py --measured > "$d/measured.json" 2>"$d/measured.stderr"
echo 'Measured replay passed'
for name in gsm arc web; do
  "$python" -I -B pilot_a_stage1.py --study "$name" > "$d/replay_$name.json" 2>"$d/replay_$name.stderr"
  echo "$name passed"
done
date -u -Ins
