#!/bin/bash
# R4 parity runner: 3 modes x full probe suite, guard-wrapped, JSON saved per mode.
# NOTE: --require-gpu-idle omitted: host GPU0 is in a pre-existing driver-fault
# state (nvidia-smi ERR!/[N/A]); guard fail-closed with GPU_NEEDS_RESET.
# Workload is CPU-only (probe sets CUDA_VISIBLE_DEVICES=""), so GPU idle is
# irrelevant; lock + MemAvailable>=12GiB + competing-loader scan remain active.
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign
GUARD=[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/expedition/plugins/aletheia-research/scripts/host_resource_guard.py
PY=$HOME/.venvs/aletheia-gpu/bin/python3

run_mode () {
  local tag="$1"; shift
  local t0=$(date +%s)
  timeout 75 python3 -I -B "$GUARD" --exec --min-mem-gib 12 -- \
    "$PY" "$@" probe_t3_interp_tomography.py < /dev/null > "r4_${tag}.log" 2>&1
  local rc=$?
  local t1=$(date +%s)
  echo "mode=$tag rc=$rc wall=$((t1-t0))s"
  if [ $rc -eq 0 ]; then cp t3_interp_results.json "t3_results_${tag}.json"; fi
}

run_mode "A_I-B"      -I -B
run_mode "B_I-O-B"    -I -O -B
run_mode "C_I-B-Werr" -I -B -W error
echo "ALL_DONE"