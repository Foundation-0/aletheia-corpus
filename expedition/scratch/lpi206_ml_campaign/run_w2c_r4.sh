#!/bin/bash
# R4 parity runner for W2C: 3 modes x full probe, guard-wrapped, JSON per mode.
# --require-gpu-idle omitted: host GPU0 pre-existing driver-fault state;
# workload is CPU-only (probe sets CUDA_VISIBLE_DEVICES="").
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign
GUARD=[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/expedition/plugins/aletheia-research/scripts/host_resource_guard.py
PY=$HOME/.venvs/aletheia-gpu/bin/python3

run_mode () {
  local tag="$1"; shift
  local t0=$(date +%s)
  timeout 90 python3 -I -B "$GUARD" --exec --min-mem-gib 12 -- \
    env CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 \
    "$PY" "$@" probe_w2c_universal_cathedral.py < /dev/null > "w2c_r4_${tag}.log" 2>&1
  local rc=$?
  local t1=$(date +%s)
  echo "mode=$tag rc=$rc wall=$((t1-t0))s"
  if [ $rc -eq 0 ]; then cp w2c_results.json "w2c_results_${tag}.json"; fi
}

run_mode "A_I-B"      -I -B
run_mode "B_I-O-B"    -I -O -B
run_mode "C_I-B-Werr" -I -B -W error
echo "ALL_DONE"
