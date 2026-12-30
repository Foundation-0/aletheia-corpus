#!/usr/bin/env bash
# Guarded Lean verification: flock-serialized, memory-guarded.
# Never calls leanchecker --help/--version (4.37.1 RAM-leak bug).
set -u
LEAN_DIR="$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_matroidal_kst_f2/lean"
LOCK="$HOME/.cache/aletheia-pools/lean.lock"
LOG="$LEAN_DIR/lean_verify.log"
cd "$LEAN_DIR" || exit 1

exec > >(tee -a "$LOG") 2>&1
echo "=== runner start $(date -u +%FT%TZ) ==="

# Acquire the serialized Lean lock (blocks until free).
echo "waiting for flock $LOCK ..."
exec 9>"$LOCK"
flock 9
echo "flock acquired $(date -u +%FT%TZ)"

mem_gib() { awk '/MemAvailable/{printf "%.2f", $2/1048576}' /proc/meminfo; }
gpu_mib() { nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits 2>/dev/null | head -1 || echo 0; }

# Memory guard: wait until MemAvailable >= 12 GiB and GPU < 200 MiB.
waited=0
while true; do
  m=$(mem_gib); g=$(gpu_mib)
  ok=$(awk -v m="$m" -v g="$g" 'BEGIN{print (m+0>=12.0 && g+0<200)?1:0}')
  if [ "$ok" = "1" ]; then
    echo "host guard OK: MemAvailable=${m} GiB GPU=${g} MiB"
    break
  fi
  if [ "$waited" -ge 240 ]; then
    echo "FATAL: host guard not satisfied after ${waited}s (Mem=${m} GiB GPU=${g} MiB)"
    exit 3
  fi
  echo "host guard wait: Mem=${m} GiB GPU=${g} MiB (need >=12 GiB, <200 MiB); slept ${waited}s"
  sleep 10; waited=$((waited+10))
done

echo "=== lake build ==="
lake build
RC_BUILD=$?
echo "lake build RC=$RC_BUILD"
[ "$RC_BUILD" -ne 0 ] && exit 4

echo "=== #print axioms (lake env lean Axioms.lean) ==="
lake env lean Axioms.lean > axioms.out 2> axioms.err
RC_AX=$?
echo "axioms RC=$RC_AX"
echo "--- axioms.stdout ---"; cat axioms.out
echo "--- axioms.stderr ---"; cat axioms.err
[ "$RC_AX" -ne 0 ] && exit 5

echo "=== leanchecker --fresh BinaryMatroidalKst (timeout 300) ==="
# Re-check host guard immediately before the leak-sensitive step.
m=$(mem_gib); g=$(gpu_mib)
echo "pre-leanchecker: Mem=${m} GiB GPU=${g} MiB"
timeout 300 lake env "$HOME/.local/bin/leanchecker" --fresh BinaryMatroidalKst
RC_LC=$?
echo "leanchecker RC=$RC_LC"

echo "=== runner done $(date -u +%FT%TZ) build=$RC_BUILD axioms=$RC_AX leanchecker=$RC_LC ==="
# exit nonzero if any stage failed
if [ "$RC_BUILD" -ne 0 ] || [ "$RC_AX" -ne 0 ] || [ "$RC_LC" -ne 0 ]; then exit 6; fi
exit 0
