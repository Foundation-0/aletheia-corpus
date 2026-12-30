#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
while [[ ! -f raw/ladder_all.post_mib ]]; do sleep 3; done
grep -q ' 0 [0-5]$' raw/ladder_all.post_mib
for label in archive_all diagnostic_all serving_24017 serving_24043 serving_24089; do
    while true; do
        if [[ -f raw/$label.post_mib ]]; then grep -q ' 0 [0-5]$' "raw/$label.post_mib"; break; fi
        if awk '/^MemAvailable:/{exit !($2>=10900000)}' /proc/meminfo; then
            rc=0; ./guard.sh "$label" || rc=$?
            if [[ $rc == 0 ]]; then break; fi
            if [[ $rc != 75 ]]; then exit "$rc"; fi
        fi
        sleep 5
    done
done
