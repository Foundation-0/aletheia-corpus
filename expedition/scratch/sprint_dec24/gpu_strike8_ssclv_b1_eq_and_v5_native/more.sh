#!/bin/bash
set -eu
until test -f deliverable/results/native-dense.mib; do sleep 3; done
bash queue.sh language 11 language 22 language 33 fusion hybrid
