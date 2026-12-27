#!/bin/bash
set -eu
cd "$(dirname "$0")"
await_job() {
    local name=$1
    while [ ! -s "$name.mib" ]; do
        if [ -f "$name.log" ] && grep -q 'Traceback\|ERROR:' "$name.log"; then tail -16 "$name.log"; return 1; fi
        sleep 2
    done
    [[ $(cat "$name.mib") -lt 50 ]] && grep -q '^post_cleanup_allocated_bytes 0$' "$name.log" && ! grep -q Traceback "$name.log"
}
await_job "$1"
shift
for task in "$@"; do
    bash gpu.sh $task
done
