#!/bin/bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/deliverable
exec python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- "$@"
