#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for worker in "$@"; do
    while ! awk '/^MemAvailable:/{exit ($2 < 8388608)}' /proc/meminfo; do sleep 5; done
    ./guard.sh "$worker"
done
