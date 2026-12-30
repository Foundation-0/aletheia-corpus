#!/bin/bash
# Build all 4 modules, run leanchecker --fresh on each, run check_controls.sh
# All under flock + systemd-run MemoryMax=8G. CPU-only.
set -u
export CUDA_VISIBLE_DEVICES=""
export PYTHONDONTWRITEBYTECODE=1

LEAN_DIR="$HOME/.cache/pr_stage/physics0_cuprate_ttprime/studies/cuprate-ttprime-hubbard-u8-n78/lean"
LOCK="$HOME/.cache/aletheia-pools/lean.lock"
OUT="$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus15_cuprate_ttprime_hubbard/lean_pipeline_output.txt"

mkdir -p "$(dirname "$OUT")"
: > "$OUT"

log() { echo "[$(date '+%Y-%m-%d %H:%M:%S')] $*" | tee -a "$OUT"; }

# Acquire flock, then run everything inside systemd-run scope
(
  flock -x 9
  log "flock acquired"

  cd "$LEAN_DIR" || { log "FATAL: cannot cd to $LEAN_DIR"; exit 2; }

  # Build each module sequentially (memory constraint: one at a time under 8G)
  for m in TpM15 Tp0New TpM14 TpP15; do
    log "=== lake build $m ==="
    s=$(date +%s)
    systemd-run --user --scope -p MemoryMax=8G lake build "$m" >> "$OUT" 2>&1
    rc=$?
    e=$(date +%s)
    log "build_$m rc=$rc wall=$((e-s))s"
    if [ $rc -ne 0 ]; then
      log "FATAL: build $m failed rc=$rc"
      exit 3
    fi
  done

  # Verify all 4 .olean files exist
  log "=== checking .olean files ==="
  for m in TpM15 Tp0New TpM14 TpP15; do
    olean=$(find .lake -name "${m}.olean" 2>/dev/null | head -1)
    if [ -n "$olean" ]; then
      log "olean $m: $olean ($(stat -c %s "$olean") bytes, mtime $(stat -c %Y "$olean"))"
    else
      log "FATAL: no .olean for $m"
      exit 4
    fi
  done

  # Run leanchecker --fresh on each module
  for m in TpM15 Tp0New TpM14 TpP15; do
    log "=== leanchecker --fresh $m ==="
    s=$(date +%s)
    systemd-run --user --scope -p MemoryMax=8G lake env leanchecker --fresh "$m" >> "$OUT" 2>&1
    rc=$?
    e=$(date +%s)
    log "check_$m rc=$rc wall=$((e-s))s"
    if [ $rc -ne 0 ]; then
      log "FATAL: leanchecker $m failed rc=$rc"
      exit 5
    fi
  done

  # Run check_controls.sh
  log "=== bash dev/check_controls.sh ==="
  s=$(date +%s)
  systemd-run --user --scope -p MemoryMax=8G bash dev/check_controls.sh >> "$OUT" 2>&1
  rc=$?
  e=$(date +%s)
  log "controls rc=$rc wall=$((e-s))s"

  log "=== PIPELINE DONE rc=$rc ==="
  exit $rc
) 9> "$LOCK"
