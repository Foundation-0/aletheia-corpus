#!/bin/bash
set -eu
while ! grep -q '^post-exit ' bridge.log; do sleep 3; done
grep -q '^post-exit [0-9] MiB' bridge.log
grep -q 'post_cleanup_allocated_bytes 0' bridge.log
./retry.sh bridge isolate > isolate.log 2>&1
for seed in 11 22 33; do
    ./retry.sh loops "$seed" > "loops-$seed.log" 2>&1
done
