#!/bin/bash
set -eu
cd "$(dirname "$0")"
until grep -qs '^post_exit_mib=' run_lut_per_proj.log; do sleep 3; done
grep -qx 'cleanup_bytes 0' run_lut_per_proj.log
grep -Eq '^post_exit_mib=([0-9]|[1-4][0-9])$' run_lut_per_proj.log
test -s deliverable/results/lut_per_proj.json
./measure.sh
