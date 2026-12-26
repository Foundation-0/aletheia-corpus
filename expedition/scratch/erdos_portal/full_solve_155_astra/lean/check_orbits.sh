#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
timeout -k 5 180 lake build OrbitExamples > OrbitExamples.log 2>&1
echo 'lake build OrbitExamples RC=0' >> OrbitExamples.log
timeout -k 5 240 lake env leanchecker --fresh -v OrbitExamples > orbit_replay.log 2>&1
echo 'leanchecker --fresh OrbitExamples RC=0' >> orbit_replay.log
cat orbit_replay.log
