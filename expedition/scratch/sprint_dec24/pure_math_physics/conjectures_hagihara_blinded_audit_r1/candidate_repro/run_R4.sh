#!/bin/bash
# R4 parity runner: 3 scripts x 4 interpreter modes; records rc, stderr size, stdout sha256.
set -u
cd "$(dirname "$0")"
PY=/usr/bin/python3
OUT=R4.json
TMP=$(mktemp -d)
scripts="verify_conjectures_exact.py mutate_conjectures_exact.py independent_recheck.py"
modes=("-I -B" "-I -O -B" "-I -B -W error" "ENV -I -B")
echo -n '{"interpreter":"'"$($PY -c 'import sys;print(sys.version.split()[0])')"'","runs":[' > $OUT
first=1; allok=1
for s in $scripts; do
  ref=""
  for i in 0 1 2 3; do
    m="${modes[$i]}"
    if [ "$i" = 3 ]; then
      CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C $PY -I -B $s > $TMP/o 2> $TMP/e; rc=$?
      label='CUDA_VISIBLE_DEVICES=\"\" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C -I -B'
    else
      $PY $m $s > $TMP/o 2> $TMP/e; rc=$?
      label="$m"
    fi
    h=$(sha256sum < $TMP/o | cut -d' ' -f1); es=$(stat -c %s $TMP/e); last=$(tail -1 $TMP/o | tr -d '"\\')
    [ -z "$ref" ] && ref=$h
    same=true; [ "$h" != "$ref" ] && same=false && allok=0
    [ "$rc" != 0 ] && allok=0; [ "$es" != 0 ] && allok=0
    [ $first = 1 ] || echo -n ',' >> $OUT; first=0
    echo -n "{\"script\":\"$s\",\"mode\":\"$label\",\"rc\":$rc,\"stderr_bytes\":$es,\"stdout_sha256\":\"$h\",\"identical_to_mode0\":$same,\"last_line\":\"$last\"}" >> $OUT
  done
done
echo "],\"all_rc0_no_stderr_identical\":$([ $allok = 1 ] && echo true || echo false)}" >> $OUT
rm -rf $TMP
cat $OUT
