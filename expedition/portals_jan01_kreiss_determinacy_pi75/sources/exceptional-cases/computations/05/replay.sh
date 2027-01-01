#!/usr/bin/env bash
unset PYTHONOPTIMIZE
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
extra=""
if test "$#" -gt 0; then extra=$(cd "$1" && pwd); fi
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 LC_ALL=C
cd "$work"
cp "$src"/base/{RE6,HE6} "$src"/logs/final.rows .
g++ -O3 -std=c++17 -ftrapv "$src/base/facets.cpp" -o facets
./facets E6 >E6
python3 "$src/base/audit.py"
python3 "$src/base/positive.py" E6 HE6
./facets E7 >E7
bash "$src/facets/regular.sh"
grep '^A ' A7r | cmp - <(gzip -dc "$src/certificates/E7-orbits.txt.gz")
python3 "$src/certificates/terminal.py"
g++ -O3 -std=c++17 -ftrapv "$src/facets/weyl.cpp" -o weyl
./weyl < final.rows >weyl.log
cmp weyl.log "$src/logs/final-weyl.log"
g++ -O3 -std=c++17 -march=native "$src/certificates/verify.cpp" -o verify
python3 "$src/certificates/readframes.py" "$src/certificates/chunk.1228.zst" "$src/ranges.tsv" 1 chunk.1228
if test -n "$extra"; then
    (cd "$extra" && sha256sum -c SHA256SUMS)
    cmp "$extra/ranges.tsv" "$src/ranges.tsv"
    python3 "$src/certificates/readframes.py" "$extra/E7-witnesses.zst" "$src/ranges.tsv" "${2:-1}"
fi
printf '%s\n' 'All selected checks passed.'
