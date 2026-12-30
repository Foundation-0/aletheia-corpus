#!/bin/bash
cd "$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus08_sub200_qldpc_f4_w188"
python3 -I -B opus08_verify.py > audit/r4_run1.json 2> audit/r4_run1.err; echo "RC1=$?" > audit/r4_rc.txt
python3 -I -O -B opus08_verify.py > audit/r4_run2.json 2> audit/r4_run2.err; echo "RC2=$?" >> audit/r4_rc.txt
python3 -I -B -W error opus08_verify.py > audit/r4_run3.json 2> audit/r4_run3.err; echo "RC3=$?" >> audit/r4_rc.txt
sha256sum audit/r4_run1.json audit/r4_run2.json audit/r4_run3.json > audit/r4_sha.txt
echo DONE >> audit/r4_rc.txt
