#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
until grep -q KEEP_M2_V2 chain.log; do sleep 2; done
./cpu.sh write_docs.py
./finish.sh
./cpu.sh report.py
wc -l ASTRA_GPU_STRIKE21_REPORT.md
