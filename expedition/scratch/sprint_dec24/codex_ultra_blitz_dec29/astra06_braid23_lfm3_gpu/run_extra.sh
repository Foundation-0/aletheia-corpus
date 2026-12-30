#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for script in birth mixed; do
  ./guard.sh "$script.py" > "receipts/$script.log" 2>&1 || { tail -25 "receipts/$script.log"; exit 1; }
  tail -6 "receipts/$script.log"
done
