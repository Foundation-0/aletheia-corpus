#!/usr/bin/env bash
# run_3mode_check.sh <python_file> [extra args...]
# Independent 3-mode determinism gate for flash-graph-verify.
# Runs the target under:
#   mode A: python3 -I -B
#   mode B: python3 -I -O -B
#   mode C: python3 -I -B -W error
# with PYTHONDONTWRITEBYTECODE=1 (PYCACHE=0) and requires:
#   - exit 0 in all 3 modes
#   - byte-identical stdout across all 3 modes
#   - 0 B stderr in all 3 modes
#   - zero NEW __pycache__ / *.pyc artifacts in the target's directory
# Exit 0 only if all gates pass. Prints a compact verdict line.
set -u
TARGET="$(readlink -f "${1:?usage: run_3mode_check.sh <python_file> [args...]}")"
shift
DIR="$(dirname "$TARGET")"
BASE="$(basename "$TARGET")"
T="${TMPDIR:-/tmp}/fgv_3mode_$$"
mkdir -p "$T"

export PYTHONDONTWRITEBYTECODE=1
export PYTHONHASHSEED=0

snapshot() { find "$DIR" -name '__pycache__' -o -name '*.pyc' 2>/dev/null | sort; }
snapshot >"$T/pyc_before"

rcA=$(cd "$DIR" && python3 -I -B "$BASE" "$@" >"$T/A.out" 2>"$T/A.err"; echo $?)
rcB=$(cd "$DIR" && python3 -I -O -B "$BASE" "$@" >"$T/B.out" 2>"$T/B.err"; echo $?)
rcC=$(cd "$DIR" && python3 -I -B -W error "$BASE" "$@" >"$T/C.out" 2>"$T/C.err"; echo $?)

snapshot >"$T/pyc_after"

fail=0
for m in A B C; do
  eval "rc=\$rc$m"
  if [ "$rc" != "0" ]; then echo "FAIL mode $m exit=$rc"; fail=1; fi
  sz=$(stat -c%s "$T/$m.err")
  if [ "$sz" != "0" ]; then echo "FAIL mode $m stderr=${sz}B"; fail=1; fi
done

if ! cmp -s "$T/A.out" "$T/B.out"; then echo "FAIL stdout A!=B"; fail=1; fi
if ! cmp -s "$T/A.out" "$T/C.out"; then echo "FAIL stdout A!=C"; fail=1; fi

newpc=$(comm -13 "$T/pyc_before" "$T/pyc_after")
if [ -n "$newpc" ]; then echo "FAIL new pycache artifacts:"; echo "$newpc"; fail=1; fi

if [ "$fail" = "0" ]; then
  sha=$(sha256sum "$T/A.out" | cut -d' ' -f1)
  lines=$(wc -l <"$T/A.out")
  echo "PASS 3mode byte-identical stdout sha256=$sha lines=$lines stderr=0B pycache=0"
  rm -rf "$T"
  exit 0
else
  echo "artifacts kept in $T"
  exit 1
fi
