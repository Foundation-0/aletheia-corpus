#!/bin/bash
set -eu
export CUDA_VISIBLE_DEVICES=""
export OMP_NUM_THREADS=1
{
    date --iso-8601=seconds
    cat /proc/loadavg
    cpu=$(python3 -I -B choose_cpu.py)
    echo "CPU $cpu with siblings"
    cat "/sys/devices/system/cpu/cpu$cpu/topology/thread_siblings_list"
    grep '^cpu' /proc/stat
    python3 -I -B run_checked.py taskset -c "$cpu" ./door36 --bench > measure.tmp
    grep '^cpu' /proc/stat
    cat /proc/loadavg
    date --iso-8601=seconds
    tail -1 measure.tmp
    sed '$d' measure.tmp > raw.csv
    rm measure.tmp
} >bench.log 2>&1
