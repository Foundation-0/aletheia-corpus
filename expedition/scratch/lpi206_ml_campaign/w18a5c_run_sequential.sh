#!/usr/bin/env bash
set -euo pipefail
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign
for model in B I; do
  for run in 1 2 3; do
    case "$run" in
      1) flags=(-I -B);;
      2) flags=(-I -O -B);;
      3) flags=(-I -B -W error);;
    esac
    printf 'START %s r%s\n' "$model" "$run"
    TIMEFORMAT='WALL_SECONDS=%R'
    time (CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --timeout-seconds 600 -- "$HOME/.venvs/aletheia-gpu/bin/python3" "${flags[@]}" scripts/probe_w18a5c_fast_cached.py --model "$model" --out "w18a5c_${model}_r${run}.json" > "w18a5c_${model}_r${run}.log" 2>&1) 2> "w18a5c_${model}_r${run}.time"
    sha256sum "w18a5c_${model}_r${run}.json"
    if (( run > 1 )); then cmp "w18a5c_${model}_r1.json" "w18a5c_${model}_r${run}.json"; fi
  done
done
