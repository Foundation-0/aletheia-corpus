#!/bin/bash
# top.sh: elaborate the top-level file against the finished segments (run under guard.sh)
cd "$(dirname "$0")/.."; LEAN_PATH=.lake/build/lib/lean timeout 200 lean Hubbard.lean 2>&1 | cut -c1-400 | head -40; exit ${PIPESTATUS[0]}
