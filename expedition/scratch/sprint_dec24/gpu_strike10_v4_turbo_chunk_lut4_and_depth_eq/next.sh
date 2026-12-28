#!/bin/bash
set -eu
until [[ -s deliverable/results/depth-11.mib ]]; do sleep 3; done
./run.sh micro pairs
./run.sh decode final
