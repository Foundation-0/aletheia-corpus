#!/bin/bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v42_finite_groups_sylow_a5_burnside/deliverable
SECONDS=0
lake build --wfail 2>&1 | grep -v -e '^trace' -e '^✔' | cut -c1-900 | head -${1:-90}
echo "[$SECONDS s]"
