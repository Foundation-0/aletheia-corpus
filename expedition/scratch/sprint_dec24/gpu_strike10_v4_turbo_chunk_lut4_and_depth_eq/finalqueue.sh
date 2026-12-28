#!/bin/bash
set -eu
until [[ -s deliverable/results/decode-final.mib ]]; do sleep 4; done
./run.sh depth 22
./run.sh depth 33
./run.sh spec lookup
