#!/bin/bash
set -eu
until grep -qs '^post_exit_mib=' run_third.log; do sleep 2; done
grep -qx 'cleanup_bytes 0' run_third.log
grep -Eq '^post_exit_mib=([0-9]|[1-4][0-9])$' run_third.log
for k in global per_proj; do ./gpu.sh lut_$k deliverable/centroids.py "$k"; done
