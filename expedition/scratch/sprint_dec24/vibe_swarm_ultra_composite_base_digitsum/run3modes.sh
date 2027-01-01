#!/usr/bin/env bash
# 3-mode verification harness: -I -B / -I -O -B / -I -B -W error
# Checks: rc=0, 0-byte stderr, no __pycache__, byte-identical stdout across modes.
# Usage: ./run3modes.sh <script.py> [tag]
set -u
cd "$(dirname "$0")"
script="$1"
tag="${2:-$(basename "$script" .py)}"
outdir="/tmp/fbv/3mode"
mkdir -p "$outdir"
rm -rf __pycache__

run_mode() {
  local mode="$1"; shift
  local out="$outdir/${tag}.${mode}.out" err="$outdir/${tag}.${mode}.err"
  local t0 t1
  t0=$(date +%s%N)
  PYTHONDONTWRITEBYTECODE=1 PYTHONPYCACHEPREFIX=/dev/null python3 "$@" "$script" >"$out" 2>"$err"
  local rc=$?
  t1=$(date +%s%N)
  echo "$rc $(( (t1 - t0) / 1000000 )) $(wc -c <"$err")"
}

echo "== $script =="
read -r rc1 ms1 e1 <<<"$(run_mode m1 -I -B)"
read -r rc2 ms2 e2 <<<"$(run_mode m2 -I -O -B)"
read -r rc3 ms3 e3 <<<"$(run_mode m3 -I -B -W error)"
pycache=$(find . -name __pycache__ -newer "$script" 2>/dev/null | head -1)
ident=no
cmp -s "$outdir/${tag}.m1.out" "$outdir/${tag}.m2.out" && \
cmp -s "$outdir/${tag}.m1.out" "$outdir/${tag}.m3.out" && ident=yes
echo "rc: $rc1 $rc2 $rc3 | ms: $ms1 $ms2 $ms3 | stderrB: $e1 $e2 $e3 | stdout-identical: $ident | pycache: ${pycache:-none}"
if [ "$rc1$rc2$rc3" != "000" ] || [ "$e1$e2$e3" != "000" ] || [ "$ident" != "yes" ] || [ -n "$pycache" ]; then
  echo "MODE-CHECK-FAIL $tag"
  exit 1
fi
echo "MODE-CHECK-PASS $tag"
