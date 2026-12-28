#!/bin/bash
set -eu
while [[ ! -f results/decode-interleaved.mib ]];do sleep 1; done
grep -q '"success": true' results/decode-interleaved.nvml.json
./stage.sh components profile
./stage.sh reload_check anchor
./stage.sh reload_check cold
