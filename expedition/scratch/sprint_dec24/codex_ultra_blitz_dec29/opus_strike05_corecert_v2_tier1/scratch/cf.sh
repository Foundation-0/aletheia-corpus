#!/bin/bash
# Compile each given Lean file (pure Init, warnings as errors); full log to ../build_logs/<f>.log,
# compact summary (error locations + exit/RSS line) to stdout.
here="$(dirname "$(readlink -f "$0")")"
for f in "$@"; do
  log="$here/../build_logs/$(basename "$f").log"
  python3 -I -B "$here/rss.py" lean -j1 -M 1500 -DwarningAsError=true -DautoImplicit=false "$f" > "$log" 2>&1
  echo "### $f :: $(grep -c ': error' "$log") errors :: $(tail -1 "$log")"
  grep -E '^[^ ]+\.lean:[0-9]+:[0-9]+: (error|warning)' "$log" | cut -c1-160 | head -40
done
