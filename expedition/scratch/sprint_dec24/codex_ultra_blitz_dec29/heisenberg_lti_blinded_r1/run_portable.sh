#!/bin/bash
set -eu
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
run_record() {
    local out="$1" rc=0
    shift
    "$@" > "$out.log" 2> "$out.err" || rc=$?
    printf '%s ' "$@" > "$out.status"
    echo "exit=$rc" >> "$out.status"
    test "$rc" = 0 && test ! -s "$out.err" || exit 1
    sha256sum "$out.log"
}
v=patched_verify_test/independent_heisenberg_recheck.py
run_record portable.base python3 -I -B "$v"
run_record portable.opt python3 -I -O -B "$v"
run_record portable.warn python3 -I -B -W error "$v"
for mode in base opt warn; do cmp independent.base.log "portable.$mode.log"; done
