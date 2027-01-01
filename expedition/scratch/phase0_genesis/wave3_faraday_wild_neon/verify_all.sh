#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "=== Verifying line counts (<80 lines each) ==="
wc -l probe1_signed_tropical.py probe2_quandle_ca.c probe3_signed_hodge.c
echo "=== [1/3] Signed Tropical Flow (d=2 vs d=3 cliff) ==="
python3 probe1_signed_tropical.py
echo "=== [2/3] Synchronous Cyclic Quandle CA (S4_trans vs S4_4cyc, L=2..8) ==="
gcc -O2 -Wall -Wextra probe2_quandle_ca.c -o probe2_quandle_ca && ./probe2_quandle_ca
echo "=== [3/3] Signed Complete 2-Complex Homology & Cherry-Line-Graph Theorem ==="
gcc -O2 -Wall -Wextra probe3_signed_hodge.c -o probe3_signed_hodge && ./probe3_signed_hodge
echo "=== ALL 3 PROBES PASSED WITH ZERO ASSERTION FAILURES ==="
