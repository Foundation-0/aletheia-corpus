#!/bin/bash
set -eu
B=$(cd "$(dirname "$0")" && pwd)
source "$B/env.sh"
cd "$B/deliverable"
if [[ $1 == decode && ! -f results/order-scalar.mib ]]; then bash "$B/run.sh" order scalar; fi
if [[ $1 == distill && ! -f results/columns-aligned.mib ]]; then bash "$B/run.sh" columns aligned; fi
log="$B/$1-$2.log"
until ./stage.sh "$@" > "$log" 2>&1; do
  if ! grep -q '^ERROR\[' "$log" || grep -q 'post-exit' "$log"; then tail -35 "$log"; exit 1; fi
  head -1 "$log" >> "$B/admission.log"
  sleep 10
done
tail -5 "$log"
