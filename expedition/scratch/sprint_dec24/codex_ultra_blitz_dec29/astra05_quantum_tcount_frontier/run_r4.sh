#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES=""
mkdir -p receipts
run_mode() {
    local mode="$1"
    shift
    local out="receipts/$mode.stdout" err="receipts/$mode.stderr"
    python3 "$@" verify_quantum_tcount.py > "$out" 2> "$err"
    test ! -s "$err"
    grep -q '^PASS 19 benchmarks 73 candidates 12 replays 102/102 rejected$' "$out"
    printf '%s exit=0 stderr_bytes=%d stdout_sha256=%s\n' "$mode" "$(wc -c < "$err")" "$(sha256sum "$out" | cut -d' ' -f1)"
}
{
    python3 --version
    sha256sum verify_quantum_tcount.py
    run_mode isolated -I -B
    run_mode optimized -I -O -B
    run_mode warnings -I -B -W error
    cmp receipts/isolated.stdout receipts/optimized.stdout
    cmp receipts/isolated.stdout receipts/warnings.stdout
    tail -4 receipts/isolated.stdout
    printf '%s\n' '3/3 byte-identical, stderr empty'
} | tee receipts/R4.txt
