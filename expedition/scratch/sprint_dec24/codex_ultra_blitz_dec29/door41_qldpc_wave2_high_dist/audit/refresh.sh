#!/bin/bash
set -euo pipefail
source env.sh
mark=snap$(date -u +%H%M%S)
python3 audit/fetch.py "$mark" >"audit/$mark.log"
python3 audit/current.py "$mark" $(cat selection.txt) >"audit/$mark-compare.log"
head -1 "audit/$mark.log"
if grep -q BLOCK "audit/$mark-compare.log";then echo 'review blocker';exit 1;fi
prev=prior$(date -u +%H%M%S)
for suffix in '' .log -compare.log;do
 mv "audit/final$suffix" "audit/$prev$suffix"
 mv "audit/$mark$suffix" "audit/final$suffix"
done
if ! cmp -s receipts/full-live.base audit/final/head.txt;then
 bash integrate.sh >integration.log 2>&1
fi
if cmp -s "audit/$prev/head.txt" audit/final/head.txt && cmp -s "audit/$prev/pending.csv" audit/final/pending.csv;then
 for name in metrics.csv memories.csv metrics-diff.json pack.json inequivalence.csv;do cp "audit/$prev/$name" "audit/final/$name";done
else
 ulimit -v 800000
 "$py" -I -B audit/full.py >audit/full.log
 "$py" -I -B audit/weight.py >audit/weight.log
fi
echo verified
