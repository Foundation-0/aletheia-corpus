#!/bin/bash
# Local R4 3/3 portability driver for peer_audit scripts.
# Lives outside the git repo; NOT staged. Usage: driver.sh <stem> [stem...]
set -u
PY=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
BASE=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work_commit5
PA=$BASE/continuum/studies/entropic-madelung-equilibrium/analysis/peer_audit
RC=$BASE/receipts
mkdir -p "$RC"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cd "$PA" || exit 1
status=0
for stem in "$@"; do
  for mode in plain opt strict; do
    flags=(-I -B)
    if [ "$mode" = opt ]; then flags=(-I -O -B); fi
    if [ "$mode" = strict ]; then flags=(-I -B -W error); fi
    t0=$(date +%s.%N)
    "$PY" "${flags[@]}" "$stem.py" >"$RC/$stem.$mode.out" 2>"$RC/$stem.$mode.err"
    rc=$?
    t1=$(date +%s.%N)
    secs=$(awk -v a="$t0" -v b="$t1" 'BEGIN{printf "%.1f", b-a}')
    echo "$stem $mode rc=$rc secs=$secs"
    if [ $rc -ne 0 ]; then status=1; fi
    if [ -s "$RC/$stem.$mode.err" ]; then echo "STDERR_NONEMPTY $stem $mode"; status=1; fi
    if [ -f "$stem.json" ]; then sha256sum "$stem.json" | awk '{print $1}' > "$RC/$stem.$mode.jsonhash"; fi
    sha256sum "$RC/$stem.$mode.out" | awk '{print $1}' > "$RC/$stem.$mode.outhash"
  done
  if ! cmp -s "$RC/$stem.plain.out" "$RC/$stem.opt.out" || ! cmp -s "$RC/$stem.plain.out" "$RC/$stem.strict.out"; then
    echo "STDOUT_MISMATCH $stem"; status=1
  fi
  if [ -f "$RC/$stem.plain.jsonhash" ]; then
    if ! cmp -s "$RC/$stem.plain.jsonhash" "$RC/$stem.opt.jsonhash" || ! cmp -s "$RC/$stem.plain.jsonhash" "$RC/$stem.strict.jsonhash"; then
      echo "JSONHASH_MISMATCH $stem"; status=1
    fi
  fi
  echo "R4_DONE $stem"
done
echo "DRIVER_STATUS=$status"