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
v=patched_verify_test/verify_heisenberg_lti.py
run_record patched.base python3 -I -B "$v" --jobs=6
run_record patched.opt python3 -I -O -B "$v" --jobs=6
run_record patched.warn python3 -I -B -W error "$v" --jobs=6
for mode in base opt warn; do cmp candidate.base.log "patched.$mode.log"; done
run_record patched.mutations python3 -I -B patched_verify_test/mutate_heisenberg_lti.py
