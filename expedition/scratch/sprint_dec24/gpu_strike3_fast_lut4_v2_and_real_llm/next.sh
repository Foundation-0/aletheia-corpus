#!/bin/bash
set -eu
while ! test -f results/uniform.exit; do sleep 2; done
sleep 2
bash admit.sh grid1 states audit grid0 grid2 grid3 grid4
