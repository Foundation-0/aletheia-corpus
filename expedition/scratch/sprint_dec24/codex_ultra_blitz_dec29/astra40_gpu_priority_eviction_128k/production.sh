#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for task in timing_all serving_24017 serving_24043 serving_24089 archive_all stress_all; do
    sha256sum -c LOCK.sha256
    ./guard.sh "$task"
done
