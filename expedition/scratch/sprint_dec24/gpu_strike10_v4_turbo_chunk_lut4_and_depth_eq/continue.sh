#!/bin/bash
set -eu
until [[ -s deliverable/results/decode-paired.mib ]]; do sleep 3; done
./run.sh depth 11
