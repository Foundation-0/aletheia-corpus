#!/usr/bin/env bash
set -euo pipefail

CAMP="$HOME/Projects/expedition/scratch/lpi206_ml_campaign"
GUARD="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
SCRIPT="$CAMP/scripts/probe_w18a5c_fast_cached.py"
cd "$CAMP"

# 1. Wait cleanly for already-running B_r1 PID if still alive
if kill -0 1908100 2>/dev/null; then
  echo "[w18a5c] waiting for active B_r1 pid 1908100..."
  tail --pid=1908100 -f /dev/null 2>/dev/null || true
fi

run_one() {
  local tag="$1"
  local out="$2"
  shift 2
  echo "[w18a5c] running $tag -> $out ($*)"
  CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
    python3 -I -B "$GUARD" --exec --min-mem-gib 12 --timeout-seconds 720 -- \
    "$PY" "$@" "$SCRIPT" --model "$tag" --out "$out"
}

check_complete() {
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$CAMP/scripts/merge_w18a5c_results.py" --check "$1"
}

if ! check_complete "$CAMP/w18a5c_B_r1.json"; then
  run_one B "$CAMP/w18a5c_B_r1.json" -I -B
else
  echo "[w18a5c] reusing completed w18a5c_B_r1.json"
fi

run_one B "$CAMP/w18a5c_B_r2.json" -I -O -B
run_one B "$CAMP/w18a5c_B_r3.json" -I -B -W error

run_one I "$CAMP/w18a5c_I_r1.json" -I -B
run_one I "$CAMP/w18a5c_I_r2.json" -I -O -B
run_one I "$CAMP/w18a5c_I_r3.json" -I -B -W error

PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$CAMP/scripts/merge_w18a5c_results.py"
