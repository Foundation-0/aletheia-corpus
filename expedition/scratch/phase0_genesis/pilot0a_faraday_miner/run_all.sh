#!/usr/bin/env bash
# Rebuild in a fresh directory. The logged discovery run stays untouched.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d "$PWD/replay.XXXXXX")
printf 'Replay directory %s\n' "$out"
cp -- *.c *.py verify.sh "$out"
cd "$out"
for stem in faraday_{dynamics,algebra,signed_flow,density} A_audit A_holdout; do
    gcc -std=c11 -O3 -Wall -Wextra "$stem.c" -o "$stem"
done
(
./faraday_dynamics > A_scan.log
./A_audit < A_scan.log > A_audit.log
./A_holdout > A_holdout.log
) & dynamics=$!
(
./faraday_algebra > B_sweep.log
python3 B_repro.py > B_repro.log
python3 B_audit.py > B_audit.log
python3 B_dependence.py > B_dependence.log
) & algebra=$!
(
./faraday_signed_flow > C_results.log
python3 C_audit.py > C_audit.log
) & flow=$!
./faraday_density > density.raw 2> density.log
python3 density_audit.py < density.raw > density_audit.log
wait "$dynamics"
wait "$algebra"
wait "$flow"
python3 boundary.py > boundary.log
./verify.sh > verification.log
cat verification.log
