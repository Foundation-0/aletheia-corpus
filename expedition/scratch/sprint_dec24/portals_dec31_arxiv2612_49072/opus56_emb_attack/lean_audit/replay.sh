#!/bin/bash
# Kernel replay of every EMB module with lean4checker (4 workers). usage: replay.sh <repo> <checker> <log>
repo=$1; chk=$2; log=$3; cd "$repo" || exit 1
mods=$(git ls-files 'EMB/*.lean' EMB.lean | sed 's/\.lean$//; s#/#.#g')
printf '%s\n' $mods | xargs -P 4 -I{} sh -c 'if nice lake env "$1" "$2" >/dev/null 2>"$3.$2.err"; then echo "REPLAY OK $2"; else echo "REPLAY FAIL $2"; fi' _ "$chk" {} "$log" > "$log.tmp"
sort "$log.tmp" > "$log"; rm -f "$log.tmp"; find "$(dirname "$log")" -name "$(basename "$log").*.err" -empty -delete; cat "$log"
