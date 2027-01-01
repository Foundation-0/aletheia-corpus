#!/bin/bash
set -eu
mkdir -p guided bin
g++ -std=c++20 -march=native -O3 guide.cpp -o bin/guide
i=0
for file in inputs/*.in; do
   echo "$file $((489010+i)) $((41+31*i))"
   i=$((i+1))
done | xargs -n3 -P3 bash -c 'set -eu; p=guided/$(basename "$1" .in); bin/guide "$1" "$2" 1800 "$3" "$p.jsonl" >"$p.log"; gzip -nf "$p.jsonl"' _
