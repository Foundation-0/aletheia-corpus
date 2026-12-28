#!/bin/bash
set -eu
while ! grep -qs '^post-exit ' loops-33.log; do sleep 4; done
grep -q 'post_cleanup_allocated_bytes 0' loops-33.log
grep -q '^post-exit [0-9] MiB' loops-33.log
for job in quality:hybrid quality:dense decode:hybrid decode:dense; do
  a=${job%:*}
  b=${job#*:}
  ./local.sh "$a" "$b" > "$a-$b.log" 2>&1
done
