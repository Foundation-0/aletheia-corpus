#!/usr/bin/env bash
set -eo pipefail
source "$(dirname "$0")/env.sh"
cd "$P"
strict_lean -o "$R/HasseWeilRealAxisDraft.olean" HasseWeilRealAxisDraft.lean 2>&1 |
  tee "$R/HasseWeilRealAxisDraft.compile.log"
bash "$R/verify.sh"
