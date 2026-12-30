#!/bin/bash
# par.sh jobs cap modules...: compile modules in parallel, each in its own memory-capped scope
j=$1;cap=$2;shift 2
printf '%s\n' "$@" | xargs -P "$j" -I{} systemd-run --user --scope -q -p MemoryMax=$cap python3 -I dev/peak.py env MEM=4000 ./c.sh {} 110 8
