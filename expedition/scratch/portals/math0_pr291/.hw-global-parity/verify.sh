#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/env.sh"
cd "$P"
strict_lean -o "$G/HasseWeilParityDraft.olean" HasseWeilParityDraft.lean 2>&1 |
  tee "$G/HasseWeilParityDraft.compile.log"
bash "$G/build.sh"
cd "$G"
for check in Axioms Signatures CheckImports; do
  strict_lean "$check.lean" 2>&1 | tee "$check.log"
done
python3 audit.py | tee audit.log
