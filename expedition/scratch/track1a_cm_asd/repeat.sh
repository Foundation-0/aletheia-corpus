#!/bin/bash
set -eu
for script in "$@"; do
  python3 -I -B "$script.py" > "$script.log"
  python3 -I -O -B "$script.py" > "$script.opt"
  python3 -I -B -W error "$script.py" > "$script.warn"
  cmp "$script.log" "$script.opt"
  cmp "$script.log" "$script.warn"
  sha256sum "$script.log" "$script.opt" "$script.warn"
  rm "$script.opt" "$script.warn"
  cat "$script.log"
done
