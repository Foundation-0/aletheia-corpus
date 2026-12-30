#!/bin/bash
# Run from any directory. Keep scratch files here, ignore environment search paths.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
for test in exact witness events search; do
    python3 -I -B -W error -c 'import runpy,sys,os
sys.path.append(os.getcwd())
runpy.run_path(sys.argv[1],run_name="__main__")' "$test.py" > "$test.repeat"
    cmp "$test.out" "$test.repeat"
    rm "$test.repeat"
    printf '%s reproduced\n' "$test"
done
