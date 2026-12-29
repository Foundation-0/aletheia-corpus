#!/bin/bash
exec python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- "$@"
