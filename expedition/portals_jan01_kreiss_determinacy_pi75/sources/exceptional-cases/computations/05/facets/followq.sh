#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=${PYTHON:-python3}
for f in "$@";do
 echo "verify $f $(date +%T)" >&2
 if [ ! -f "$f.pdone" ];then
  $py stageq.py "$f" >"$f.pstat" 2>&1
  touch "$f.pdone"
 fi
 if [ ! -f "$f.sdone" ];then
  ./strong thin2 <"$f.pr" >"$f.ss" 2>"$f.lg"
  touch "$f.sdone"
 fi
 $py verify.py "$f.ss" >"$f.verified" 2>&1
 tail -1 "$f.verified"
done
