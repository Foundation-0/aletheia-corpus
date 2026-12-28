#!/bin/bash
set -eu
cd "$(dirname "$0")"
until test -f deliverable/results/quality-dev.mib; do sleep 5; done
for task in 'columns bf16' 'quality final' 'decode hybrid' 'distill heads' 'language 11' 'language 22' 'language 33' 'ssclv 24' 'ssclv 34' 'ssclv 26' 'ssclv 36' 'ssclv 28' 'ssclv 38'; do
    read -r mod mode <<< "$task"
    if [[ ! -e "deliverable/results/$mod-$mode.mib" ]]; then bash run.sh "$mod" "$mode"; fi
done
