#!/usr/bin/env bash
# Replay the last fitted update, preserving the order of the self-play games.
set -euo pipefail
if [[ $# != 2 || ( $1 != 6.2 && $1 != 6.3 ) || -e $2 ]]; then
    echo 'Usage: bash go/refit.sh 6.3 new-policy.bin (new file only)' >&2
    exit 2
fi
root=$(cd "$(dirname "$0")" && pwd)/$1
data=$root/refit
[[ -f "$data/games.xz" && -x "$root/selected/fit" ]] || { echo 'Install the refit data and build go/ first' >&2; exit 1; }
set -o noclobber
xz -dc "$data/games.xz" | "$root/selected/fit" "$(cat "$data/seed.txt")" "$data/input.bin" > "$2"
cmp "$2" "$root/selected/policy.bin"
echo 'Refitted weights match the selected policy.'
