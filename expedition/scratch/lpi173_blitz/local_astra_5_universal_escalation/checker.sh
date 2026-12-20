#!/usr/bin/env bash
set -eu
mod=$1
mode=$2
if [ "$mode" = fresh ]; then flag=--fresh; else flag=-v; fi
log="$O/$mod.$mode"
sha256sum "$mod.lean" > "$log.source"
if "$HOME/.local/bin/leanchecker" "$flag" "$mod" >"$log.log" 2>&1; then
  echo 0 >"$log.exit"
  echo "$mod $mode clean"
else
  rc=$?
  echo "$rc" >"$log.exit"
  cat "$log.log"
  exit "$rc"
fi
