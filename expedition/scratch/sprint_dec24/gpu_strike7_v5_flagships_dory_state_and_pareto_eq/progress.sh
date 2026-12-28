#!/bin/bash
date -u
for f in isolate loops-11 loops-22 loops-33 quality-hybrid quality-dense decode-hybrid decode-dense; do
 if [[ -f $f.log ]]; then
    echo "$f"
    tail -3 "$f.log" |cut -c1-190
 fi
done
tail -1 guard.log|cut -c1-100
