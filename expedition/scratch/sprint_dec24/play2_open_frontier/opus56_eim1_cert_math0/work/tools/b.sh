#!/bin/bash
H="$(cd "$(dirname "$0")" && pwd)"; cd "$H/../../deliverable/lean"
timeout 110 lake build Eim1Cert.$1 2>&1 | grep -v '^Hint\|Replace\|^trace\|Some required\|^- Eim1\|build failed' | head -${2:-70} && "$H/ax.sh" $1 2>&1 | grep -v 'does not exist'
