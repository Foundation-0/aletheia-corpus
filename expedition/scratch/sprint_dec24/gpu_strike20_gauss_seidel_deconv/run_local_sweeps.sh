#!/bin/bash
set -eu
cd "$(dirname "$0")"
for stage in scalar adaptive second; do
    ./run_local_guard.sh deliverable/sequential.py "$stage" >"run_$stage.log" 2>&1
    tail -4 "run_$stage.log"
done
