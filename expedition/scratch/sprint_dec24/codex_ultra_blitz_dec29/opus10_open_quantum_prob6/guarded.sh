#!/usr/bin/env bash
# K-06 host guard: serialize on the pool lock, wait for >=12 GiB available RAM and <200 MiB GPU use, then run.
set -u
export CUDA_VISIBLE_DEVICES=""
exec 9>"$HOME/.cache/aletheia-pools/lean.lock"
flock -w "${LOCK_WAIT:-500}" 9 || { echo "GUARD: lock timeout" >&2; exit 97; }
for _ in $(seq 1 60); do
  avail=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)
  gpu=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits 2>/dev/null | sort -n | tail -1); gpu=${gpu:-0}
  if [ "$avail" -ge 12 ] && [ "$gpu" -lt 200 ]; then
    echo "GUARD: MemAvailable=${avail}GiB GPU=${gpu}MiB OK" >&2; exec "$@"; fi
  sleep 5
done
echo "GUARD: resources never freed (avail=${avail}GiB gpu=${gpu}MiB)" >&2; exit 98
