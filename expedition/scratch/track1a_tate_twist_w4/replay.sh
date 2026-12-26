#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for job in jobs verify; do
    python3 -I -B "$job.py" > "$job.a"
    python3 -I -O -B "$job.py" > "$job.b"
    python3 -I -B -W error "$job.py" > "$job.c"
    cmp "$job.a" "$job.b"
    cmp "$job.a" "$job.c"
    if [[ "$job" == jobs ]]; then
        mv jobs.a jobs.txt
        g++ -Wall -Wextra -O3 -fopenmp -std=c++17 grid.cpp -o grid
        ./grid < jobs.txt > data.tmp
        cmp data.tmp data.csv
        rm data.tmp
    else
        mv verify.a verify.log
    fi
    rm "$job.b" "$job.c"
    echo "$job parity PASS"
done
sha256sum jobs.txt data.csv verify.log
