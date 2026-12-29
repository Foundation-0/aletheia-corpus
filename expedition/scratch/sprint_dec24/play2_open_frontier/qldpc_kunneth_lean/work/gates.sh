#!/usr/bin/env bash
# every Lean gate in one admission, each with its own return code
w="$(cd "$(dirname "$0")" && pwd)"
for d in deliverable isolated; do
  t="$w/../deliverable"; [ $d = isolated ] && t="$w/isolated_check"
  echo "## $d"; "$w/verify_full.sh" "$t" "$w/out_$d"; echo "$d ALL_RC=$?"
  if [ $d = deliverable ]; then cd "$t"; for f in Params Export; do SECONDS=0; timeout 60 lake env lean ../work/$f.lean 2>&1 | cut -c1-600; echo "$f RC=${PIPESTATUS[0]} t=${SECONDS}s"; done; fi
done
