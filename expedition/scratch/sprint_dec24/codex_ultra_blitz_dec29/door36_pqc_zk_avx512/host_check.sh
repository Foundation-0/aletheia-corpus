#!/bin/bash
set -eu
export CUDA_VISIBLE_DEVICES=""
export LC_ALL=C
date --iso-8601=seconds
lscpu
grep -m1 '^flags' /proc/cpuinfo
for name in avx2 fma avx512f avx512ifma avx512vl avx512dq avx512bw bmi2 adx rdtscp; do
    grep -m1 '^flags' /proc/cpuinfo | grep -qw "$name" || exit 1
done
uname -a
g++ --version | head -1
python3 --version
cat /proc/sys/kernel/perf_event_paranoid
grep Cpus_allowed_list /proc/self/status
cat /sys/devices/system/cpu/cpu0/cache/index*/size
