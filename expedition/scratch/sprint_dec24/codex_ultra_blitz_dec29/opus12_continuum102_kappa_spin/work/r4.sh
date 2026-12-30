#!/bin/bash
# three interpreter modes on the study in $1; receipts in $2
S=$1; O=$2; mkdir -p $O; cd $S
run(){ n=$1; shift; python3 "$@" verify_kerr_newman_kappa_spin.py > $O/$n.out 2> $O/$n.err; echo "mode=[$*] rc=$? stderr_bytes=$(stat -c %s $O/$n.err) stdout_sha256=$(sha256sum < $O/$n.out | cut -d' ' -f1)" > $O/$n.rec; }
run 1 -I -B & run 2 -I -O -B & run 3 -I -B -W error & wait
cat $O/1.rec $O/2.rec $O/3.rec
