#!/bin/bash
set -eu
until test -f deliverable/results/decode-hybrid.mib; do sleep 2; done
bash queue.sh equilibrium 11 equilibrium 22 equilibrium 33 ssclv live native dense
