#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python="$HOME/.venvs/aletheia-gpu/bin/python3"
for mode in counter fence dual serial h2d; do
    awk -F, -v m="$mode" 'BEGIN{print "id,time"} $1==m{print $2 "," $8}' predictions.csv > "measured_$mode.csv"
    status=0
    "$python" -I -B ../dial_compiler_suite/copy_engine_calibrator.py judge "measured_$mode.csv" || status=$?
    echo "$mode judge exit=$status"
    "$python" -I -B - "$mode" "$status" <<'PY'
import sys,json
from pathlib import Path
m,status=sys.argv[1:]
if int(status)!=int(json.loads(Path('exact_scores.json').read_text())[m]['verdict']=='FAIL'):
    raise RuntimeError('standalone verdict mismatch')
PY
done
