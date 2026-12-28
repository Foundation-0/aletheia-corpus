#!/bin/bash
set -euo pipefail
python3 -I -B deliverable/src/replay.py >replay.md
python3 -I -B stager.py
cp replay.md temporary/precheck.md
bash verify.sh | tee verification.log
cmp replay.md temporary/precheck.md
python3 -I -B verify_extra.py | tee -a verification.log
python3 -I -B finish.py
nvidia-smi --query-gpu=name,memory.used,utilization.gpu --format=csv,noheader | tee -a verification.log
