#!/bin/bash
# serialised, memory-capped lake call
cd "$(dirname "$0")"; exec flock "$HOME/.cache/aletheia-pools/lean.lock" systemd-run --user --scope -q -p MemoryMax=8G bash -c "$*"
