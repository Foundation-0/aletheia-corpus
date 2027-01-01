#!/bin/sh
# Compare a new export and its predictions with the recorded run.
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
if command -v sha256sum >/dev/null 2>&1; then
    verify_checksums() { sha256sum -c -; }
else
    verify_checksums() { shasum -a 256 -c -; }
fi
cd "$1"; shift
if [ "$#" = 0 ]; then
    gzip -dc "$src/cohort.sha256.gz" >cohort
    gzip -dc "$src/predictions.csv.gz" >votes.csv
    printf '%s\n' "$src" | python3 -I -S "$src/recount.py"
    verify_checksums <checks >report || { cat report; exit 1; }
    echo "All prediction columns and the original manifest match their recorded hashes."
    exit 0
fi
awk -v s="$1" -v m="$2" '$1==s && $2==m {print $7 "  pred"}' "$src/scores.tsv" | verify_checksums
cd payload
awk -v s="$1" -v m="$2" '$1==s && $2==m {print $5 "  " $3}' "$src/payloads.tsv" >../checks
set -- ./*
test "$#" -eq "$(wc -l <../checks)"
verify_checksums <../checks
