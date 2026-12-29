#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
stage=$1
shift
log="run_$stage.log"
./guard.sh "$@" >"$log" 2>&1 || { tail -30 "$log"; exit 1; }
grep -qx 'cleanup_bytes 0' "$log"
grep -Eq '^post_exit_mib=([0-9]|[1-4][0-9])$' "$log"
tail -4 "$log"
