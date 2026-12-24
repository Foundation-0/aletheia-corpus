#!/usr/bin/env bash
set -eo pipefail
source "$(dirname "$0")/env.sh"
cd "$R"
lean --version
test -s HasseWeilRealAxisDraft.olean
test ! -s HasseWeilRealAxisDraft.compile.log
"$HOME/.local/bin/leanchecker" -v HasseWeilRealAxisDraft 2>&1 | tee HasseWeilRealAxisDraft.leanchecker.log
echo "leanchecker exit 0" | tee -a HasseWeilRealAxisDraft.leanchecker.log
for testname in Axioms Signatures; do
  strict_lean "$testname.lean" 2>&1 | tee "$testname.log"
done
for mod in HasseWeilRealAxisDraft HasseWeilZerosDraft HasseWeilFEDraft HasseWeilRat; do
  strict_lean "Check$mod.lean" 2>&1 | tee "$mod.reimport.log"
done
python3 audit.py | tee audit.log
