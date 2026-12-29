#!/bin/bash
set -euo pipefail
P="$HOME/.venvs/aletheia-gpu/bin/python3"
"$P" -I -B heldout.py
for group in teacher 0 1 2 3; do
    bash guard.sh test "$group"
done
"$P" -I -B pack.py
bash guard.sh cold
for split in wiki math arc; do
    bash guard.sh curves "$split"
done
for chunk in 0 1 2 3; do
    bash guard.sh curves long "$chunk"
done
"$P" -I -B audit.py
