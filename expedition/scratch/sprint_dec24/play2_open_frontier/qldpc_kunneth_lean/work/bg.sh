#!/usr/bin/env bash
# run check in a loop-free way and wait up to 100 s for the result
o=$(mktemp -p "$(dirname "$0")" out.XXXX)
("$(dirname "$0")/check.sh" "$@" > $o 2>&1; echo DONE >> $o) &
for i in $(seq 1 90); do sleep 0.5; tail -1 $o | grep -q DONE && break; done
echo "$o"; cat $o
