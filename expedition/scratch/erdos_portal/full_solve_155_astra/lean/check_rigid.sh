#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
timeout -k 5 180 lake build Rigid > Rigid.log 2>&1
echo 'lake build Rigid RC=0' >> Rigid.log
timeout -k 5 240 lake env leanchecker --fresh -v Rigid > rigid_replay.log 2>&1
echo 'leanchecker --fresh Rigid RC=0' >> rigid_replay.log
cat rigid_replay.log
