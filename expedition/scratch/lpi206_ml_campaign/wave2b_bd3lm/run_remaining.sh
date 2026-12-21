#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
run() {
    log=$1
    shift
    for attempt in 1 2 3; do
        if ./run_guarded.sh "$@" >> "$log" 2>&1; then return 0; fi
        sleep 10
    done
    return 1
}
for arm in FP32 PCWSC-VB H128-PCWSC-VB RandProt-Q4; do
    run "kl_$arm.log" runtime.py kl "$arm"
done
for arm in FP32 BF16 PCWSC-VB; do
    run "time_$arm.log" runtime.py time "$arm"
done
run time_packed.log runtime.py time PCWSC-VB packed
run gen_stock.log runtime.py gen FP32 stock
run gen_pc.log runtime.py gen PCWSC-VB pact packed
run gen_rand.log runtime.py gen RandProt-Q4 pact packed
run gen_random.log runtime.py gen PCWSC-VB random packed
run gen_expanded.log runtime.py gen PCWSC-VB pact
run kernel_native.log kernel_check.py kernel.so
run kernel_portable.log kernel_check.py kernel_portable.so
