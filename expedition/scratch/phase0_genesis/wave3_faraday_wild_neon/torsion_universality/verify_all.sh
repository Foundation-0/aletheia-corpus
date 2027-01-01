#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "=== [1/3] python3 -I -B ==="
python3 -I -B verify_torsion_universality.py
echo "=== [2/3] python3 -I -O -B ==="
python3 -I -O -B verify_torsion_universality.py
echo "=== [3/3] python3 -I -B -W error ==="
python3 -I -B -W error verify_torsion_universality.py
echo "=== ALL R4 CHECKS CLEAN ==="
