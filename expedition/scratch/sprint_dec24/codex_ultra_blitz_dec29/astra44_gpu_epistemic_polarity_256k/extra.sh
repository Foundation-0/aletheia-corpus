#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
while [[ ! -f raw/serving_24089.post_mib ]]; do sleep 2; done
grep -q ' 0 [0-5]$' raw/serving_24089.post_mib
while ! awk '/^MemAvailable:/{exit !($2>=10900000)}' /proc/meminfo; do sleep 4; done
./guard.sh paired_all
