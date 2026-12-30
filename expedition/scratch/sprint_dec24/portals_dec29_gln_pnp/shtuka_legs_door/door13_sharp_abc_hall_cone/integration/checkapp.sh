#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"
for f in "$@"; do
  lean -j4 -DwarningAsError=true -o ".build/$f.olean" "$f.lean" > ".build/$f.log" 2>&1 || { head -74 ".build/$f.log"; exit 1; }
  echo "$f RC=0"
done
