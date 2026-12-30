#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for s in 24017 24043 24089; do
    ./guard.sh serving_$s
done
./guard.sh streaming_long
./guard.sh precast_check
