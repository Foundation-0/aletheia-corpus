#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "=== [1/4] Python R4: python3 -I -B ==="
python3 -I -B verify_wild4_hardened.py
echo "=== [2/4] Python R4: python3 -I -O -B (stripped asserts) ==="
python3 -I -O -B verify_wild4_hardened.py
echo "=== [3/4] Python R4: python3 -I -B -W error ==="
python3 -I -B -W error verify_wild4_hardened.py
echo "=== [4/4] C Exhaustive Companion (n<=6, n=7 zero-skip, K_{2,2,2,2}) ==="
gcc -O3 -Wall -Wextra -Werror verify_exhaustive_n7_k2222.c -o verify_exhaustive_n7_k2222
./verify_exhaustive_n7_k2222
echo "=== ALL HARDENING VERIFIERS PASSED CLEANLY ==="
