#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 WEIGHTS=0
scratch="$(mktemp -d /tmp/cdqi-replay.XXXXXXXX)"
trap 'rm -rf -- "$scratch"' EXIT
py="$HOME/.venvs/aletheia-gpu/bin/python3"
run_mode() {
  local mode=$1
  shift
  "$py" "$@" replay.py > "$scratch/$mode"
}
run_mode plain -I -B & a=$!
run_mode optimized -I -O -B & b=$!
run_mode strict -I -B -W error & c=$!
wait "$a"
wait "$b"
wait "$c"
cmp "$scratch/plain" "$scratch/optimized"
cmp "$scratch/plain" "$scratch/strict"
cp "$scratch/plain" SUMMARY_R2.json
(cd "$scratch" && sha256sum plain optimized strict) > parity.sha256
cat parity.sha256
for mode in plain optimized strict; do
  case "$mode" in
    plain) opts=(-I -B);;
    optimized) opts=(-I -O -B);;
    strict) opts=(-I -B -W error);;
  esac
  "$py" "${opts[@]}" curves.py
  cp curves.svg "$scratch/$mode.svg"
  cmp "$scratch/plain.svg" "$scratch/$mode.svg"
  "$py" "${opts[@]}" findings.py > "$scratch/$mode.md"
  cmp "$scratch/plain.md" "$scratch/$mode.md"
done
cp "$scratch/plain.md" ../FINDINGS_CDQI_1M_R2.md
