#!/usr/bin/env bash
set -eu
python3 -I -B finish.py > evidence/final12.txt
python3 -I -B deliverable/tests/check.py > evidence/normal.txt
python3 -I -O -B deliverable/tests/check.py > evidence/optimized.txt
python3 -I -B -W error deliverable/tests/check.py > evidence/warnings.txt
cmp evidence/normal.txt evidence/optimized.txt
cmp evidence/normal.txt evidence/warnings.txt
cat evidence/normal.txt
