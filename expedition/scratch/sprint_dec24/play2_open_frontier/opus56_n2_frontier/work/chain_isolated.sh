#!/bin/bash
# wait for the deliverable check to finish, then run the same three guarded steps on a clean copy
while ! grep -q DONE ../deliverable/lean_verify_deliverable.log 2>/dev/null; do sleep 30; done
rm -rf [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/work/isolated_check; mkdir -p [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/work/isolated_check
cd ../deliverable && cp -r lakefile.toml lean-toolchain lake-manifest.json OreStrong.lean AxiomAudit.lean OreStrong README.md [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/work/isolated_check/
[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/work/lean_verify.sh [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/work/isolated_check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/work/lean_verify_isolated.log
