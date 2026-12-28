#!/bin/bash
set -eu
while ! test -f results/grid4.exit; do sleep 3; done
sleep 1
if [[ $(python3 -IB choose.py) == B ]]; then
   bash admit.sh adaptive_B nf4_B
fi
