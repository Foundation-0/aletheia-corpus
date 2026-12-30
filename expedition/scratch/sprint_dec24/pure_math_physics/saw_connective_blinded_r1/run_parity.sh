#!/bin/bash
# 3x R4 parity of the independent rechecker, the three modes at once
cd "$(dirname "$0")"
run(){ n=$1; shift; python3 "$@" independent_saw_recheck.py > logs/ind_$n.out 2> logs/ind_$n.err; echo "independent [$*] exit=$?" > logs/ind_$n.status; }
run 1 -I -B & run 2 -I -O -B & run 3 -I -B -W error & wait
cat logs/ind_?.status; sha256sum logs/ind_?.out; wc -c logs/ind_?.err
