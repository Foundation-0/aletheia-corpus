#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD" CUDA_CACHE_DISABLE=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
guard=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py
sha256sum -c inputs.sha256
{
    date -u
    nvcc --version
    "$py" -I -B --version
    nvidia-smi --query-gpu=name,uuid,pci.bus_id,memory.total,driver_version --format=csv
    sha256sum "$guard"
} > environment.txt
sha256sum benchmark benchmark.cu warp.cuh generate.py generated/k*.cu registry.inc programs.csv inputs.sha256 instructions.csv audit.py > acquisition.sha256
nvidia-smi --query-gpu=timestamp,uuid,clocks.sm,clocks.mem,temperature.gpu,utilization.gpu,memory.used --format=csv,nounits -lms 100 > clocks.csv &
mon=$!
trap 'kill "$mon" 2>/dev/null || true' EXIT
"$py" -I -B "$guard" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300 -- ./benchmark 2>&1 | tee run.log
kill "$mon" || true
wait "$mon" || true
trap - EXIT
sha256sum samples.csv run.log clocks.csv environment.txt >> acquisition.sha256
mib=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits)
echo "EXIT_VRAM_MIB=$mib" | tee exit_vram.txt
(( mib < 50 ))
