#!/bin/bash
set -eu
for job in diagnostic upstream; do
    bash gpu.sh "$job" base > "$job-base.log" 2>&1 || { tail -40 "$job-base.log"; exit 1; }
    tail -8 "$job-base.log"
done
