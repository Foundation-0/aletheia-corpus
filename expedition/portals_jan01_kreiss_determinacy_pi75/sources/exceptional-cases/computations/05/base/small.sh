#!/usr/bin/env bash
# The E7 small weights, of height one or two. Run in a working copy of base.
set -euo pipefail
for f in facets defects check; do
    g++ -O3 -std=c++17 -ftrapv "$f.cpp" -o "$f"
done
./facets E7 > E7
list=()
weights=()
for ((a=1;a<=7;a++));do
    for ((b=a-1;b<=7;b++));do
        m=$a
        if ((b>=a));then m="$a$b";fi
        weights+=("$m")
        list+=("AE7$m")
    done
done
printf '%s\n' "${weights[@]}" | xargs -P "${1:-1}" -n1 bash -c './defects E7 "$1" all >"AE7$1" 2>"dims7$1"' _
python3 audit.py --dimensions
./check E7 E7 "${list[@]}"
