#!/usr/bin/env bash
# Build and kernel-replay the #1210 partial-results module.
set -uo pipefail
cd "$(dirname "$0")"
timeout -k 5 1800 lake build > build.log 2>&1; b=$?
echo "lake build RC=$b" > results.log
timeout -k 5 3600 lake env leanchecker --fresh -v Erdos1210Partial > checker.log 2>&1; c=$?
echo "lake env leanchecker --fresh -v Erdos1210Partial RC=$c" >> results.log
echo "sorry_count=$(grep -c '\bsorry\b' Erdos1210Partial.lean)" >> results.log
cat results.log
