#!/bin/bash
# guard.sh cmd...: run under the shared Lean lock with >= 12 GiB free memory, an idle GPU (< 200 MiB) and a hard cgroup memory cap
H="$(cd "$(dirname "$0")" && pwd)"
exec 9>"$HOME/.cache/aletheia-pools/lean.lock"
flock -w "${LOCKWAIT:-1500}" 9 || { echo "lock timeout"; exit 97; }
for i in $(seq 1 "${TRIES:-60}"); do
  m=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo); g=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits 2>/dev/null | head -1); g=${g:-0}
  if [ "$m" -ge "${NEED:-12}" ] && [ "$g" -lt 200 ]; then ok=1; break; fi; sleep 5
done
[ "$ok" = 1 ] || { echo "guard: mem ${m}GiB gpu ${g}MiB"; exit 98; }
echo "guard ok: mem ${m}GiB gpu ${g}MiB"
systemd-run --user --scope -q -p MemoryMax="${CAP:-8G}" -p MemorySwapMax=0 python3 -I "$H/dev/peak.py" "$@" 9>&-
