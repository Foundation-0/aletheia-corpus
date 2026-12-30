#!/bin/bash
# c.sh Module [timeout] [lines]: compile one module to dev/out with a memory cap
cd "$(dirname "$0")"
s=$(date +%s%N); LEAN_PATH=dev/out timeout ${2:-150} lean -M ${MEM:-6000} -R . -o dev/out/Hubbard/$1.olean -i dev/out/Hubbard/$1.ilean Hubbard/$1.lean 2>&1 | cut -c1-300 | head -${3:-70}; echo "$1 rc ${PIPESTATUS[0]} ms $(( ($(date +%s%N)-s)/1000000 ))"
