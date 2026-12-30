#!/bin/bash
# queue.sh out cmd...: repeat guard.sh until the machine conditions are met (exit 97/98 mean "not run"), then keep the result
H="$(cd "$(dirname "$0")/.." && pwd)"; out="$1"; shift; cd "$H"
for k in $(seq 1 40); do
  ./guard.sh "$@" > "$out" 2>&1; rc=$?
  [ $rc = 97 ] || [ $rc = 98 ] || break
  sleep 10
done
echo "FINAL rc $rc $(date +%T)" >> "$out"
