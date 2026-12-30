#!/bin/bash
source env.sh
for s in "$@";do
  echo "$s $(date -u)"
  bash submit.sh "$s"
  echo "$s submit+sat=$? $(date -u)"
done
