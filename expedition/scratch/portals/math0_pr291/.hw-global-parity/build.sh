#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/env.sh"
cd "$P"
lean --version | tee "$G/lean-version.log"
grep -q 'version 4.34.1,' "$G/lean-version.log"
strict_lean -o "$G/HasseWeilGlobalParityDraft.olean" HasseWeilGlobalParityDraft.lean 2>&1 |
  tee "$G/HasseWeilGlobalParityDraft.compile.log"
cd "$G"
test ! -s HasseWeilGlobalParityDraft.compile.log
"$HOME/.local/bin/leanchecker" -v HasseWeilGlobalParityDraft 2>&1 |
  tee HasseWeilGlobalParityDraft.leanchecker.log
echo "leanchecker RC=0" | tee -a HasseWeilGlobalParityDraft.leanchecker.log
