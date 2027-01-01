#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

for f in miracle_w2c_1_coevolve.c miracle_w2c_2_signsum.c miracle_w2c_3_medquant.c; do
    lines=$(wc -l < "$f")
    echo "[check] $f: $lines lines"
    if [ "$lines" -ge 60 ]; then
        echo "ERROR: $f has $lines lines (must be < 60)" >&2
        exit 1
    fi
done

gcc -O3 -Wall -Wextra miracle_w2c_1_coevolve.c -lm -o miracle_w2c_1_coevolve
gcc -O3 -Wall -Wextra miracle_w2c_2_signsum.c -lm -o miracle_w2c_2_signsum
gcc -O3 -Wall -Wextra miracle_w2c_3_medquant.c -lm -o miracle_w2c_3_medquant

./miracle_w2c_1_coevolve
./miracle_w2c_2_signsum
./miracle_w2c_3_medquant
echo "ALL_VERIFIED_OK"
