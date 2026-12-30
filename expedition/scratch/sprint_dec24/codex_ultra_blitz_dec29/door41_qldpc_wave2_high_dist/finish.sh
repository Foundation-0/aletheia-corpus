#!/bin/bash
set -eu
source env.sh
for s in "$@";do
 while ! [ -s "receipts/$s/sat.rc" ];do
 if [ -s "receipts/$s/submit.rc" ] && [ "$(cat "receipts/$s/submit.rc")" != 0 ];then echo "failure $s";exit 1;fi
 sleep 3; done
 "$py" assemble.py "$s"
 "$py" -I -B verify_door41_qldpc.py --runs "$s" >"receipts/$s/single.log"
 "$py" writeups.py "$s"
 bash stage.sh "$s"
done
