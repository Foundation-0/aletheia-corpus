#!/bin/bash
source env.sh
ulimit -s 2048
ulimit -v 534000
for slug in "$@";do
 r="$PWD/receipts/$slug"
 f=".runs/$slug/codes/$slug.json"
 if ! [ -f "$f" ];then echo "$slug missing";continue;fi
 echo "$slug $(date -u)"
 rc=0
 (cd ".runs/$slug"; "$py" verify/certify.py "codes/$slug.json") > "$r/milp.log" 2>&1 || rc=$?
 echo "$rc" >"$r/milp.rc"
 echo "$slug rc=$rc $(date -u)"
 tail -3 "$r/milp.log"
done
