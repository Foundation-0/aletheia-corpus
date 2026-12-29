#!/bin/bash
# after the deliverable check finishes, run the same three guarded steps on a clean copy
R=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier
until grep -q '^DONE' $R/work/lean_verify_universal_deliverable.log; do sleep 3; done
I=$R/work/isolated_check; rm -rf "$I"; mkdir -p "$I"
cd $R/deliverable && tar cf - --exclude=.lake . | tar xf - -C "$I"
ls -A "$I" > $R/work/isolated_universal_files.log
$R/work/lean_verify.sh "$I" $R/work/lean_verify_universal_isolated.log
