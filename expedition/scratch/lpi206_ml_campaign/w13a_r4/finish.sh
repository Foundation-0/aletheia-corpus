#!/usr/bin/env bash
# Reuse completed, independently computed snapshots and run only missing R4 modes.
set -euo pipefail
cd "$(dirname "$0")/.."
d=w13a_r4
script=scripts/probe_w13a_changed_code_and_prefix_q.py
guard="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
py="$HOME/.venvs/aletheia-gpu/bin/python3"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
export GOMP_CPU_AFFINITY='0-3 5-6' OMP_PROC_BIND=true
export MALLOC_MMAP_THRESHOLD_=536870912 MALLOC_TRIM_THRESHOLD_=1073741824
printf '%s  %s\n' bbdf8ebac8053750a3a67d1c2fb7120061c591f1774a965f945ca1ffd4168d2a "$script" 4b348cdd1f4c84bf6581ef16253bc2a28e76ccd0358657a47331d53aac4e5f54 "$d/1.json" | sha256sum -c -
TIMEFORMAT='wall %3R'
for run in 2 3; do
  if [[ ! -e "$d/$run.json" ]]; then
    if [[ "$run" == 2 ]]; then flags=(-I -O -B); else flags=(-I -B -W error); fi
    {
      echo "${flags[@]}"
      date -u
      time python3 -I -B "$guard" --exec --min-mem-gib 12 -- "$py" "${flags[@]}" "$script"
    } 2>&1 | tee "$d/run-$run.log"
    cp w13a_results.json "$d/$run.tmp"
    mv "$d/$run.tmp" "$d/$run.json"
  fi
  cmp "$d/1.json" "$d/$run.json"
done
cmp "$d/2.json" "$d/3.json"
cmp "$d/3.json" w13a_results.json
sha256sum "$d"/{1,2,3}.json w13a_results.json "$script" | tee "$d/sha256sums"
python3 -I -B "$d/audit.py"
python3 -I -B "$d/verify.py"
