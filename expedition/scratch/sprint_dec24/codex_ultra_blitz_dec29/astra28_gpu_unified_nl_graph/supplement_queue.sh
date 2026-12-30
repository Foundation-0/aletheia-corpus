#!/usr/bin/env bash
# Serialize requested passes. Only retry guard refusals before worker entry.
set -euo pipefail
cd "$(dirname "$0")"
for pass in "$@"; do
    while true; do
        while ! awk '/^MemAvailable:/{exit ($2 < 12582912)}' /proc/meminfo; do sleep 5; done
        if ./supplement.sh "$pass"; then break; fi
        last=$(ls -t raw/"$pass".*.log | head -1)
        if [[ -f ${last%.log}.run.json ]] || ! grep -Eq '^ERROR\[(INSUFFICIENT_CPU_RAM|GPU|LOCK|HOST|HIGH|CPU|SYSTEM|RESOURCE)' "$last"; then exit 1; fi
        sleep 20
    done
done
