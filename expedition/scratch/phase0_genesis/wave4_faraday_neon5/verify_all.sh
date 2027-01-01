#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

for f in miracle_w4_1_commutator.c miracle_w4_2_blowup.py miracle_w4_3_2adic481.c; do
    lines=$(wc -l < "$f")
    echo "[LINE CHECK] $f: $lines lines (limit <80)"
    test "$lines" -lt 80
done

echo "[BUILD] Compiling exact zero-float C reproducers (-O3 -Wall -Wextra -Werror)..."
gcc -O3 -Wall -Wextra -Werror miracle_w4_1_commutator.c -o miracle_w4_1_commutator
gcc -O3 -Wall -Wextra -Werror miracle_w4_3_2adic481.c -o miracle_w4_3_2adic481

echo "[RUN 1] Miracle W4-1: Simple-Group Commutator Breathers & Cyclotomic Fricke Collapse"
./miracle_w4_1_commutator

echo "[RUN 2] Miracle W4-2: Iso-Determinantal Closed-Neighborhood Torsion Imprint in K(H[K_t])"
python3 -I -B miracle_w4_2_blowup.py

echo "[RUN 3] Miracle W4-3: sqrt(481) 2-Adic Irrational-Ray Period-14 Cliff (C1) & C4"
./miracle_w4_3_2adic481

echo "ALL WAVE-4 VERIFICATIONS PASSED (EXIT 0)"
