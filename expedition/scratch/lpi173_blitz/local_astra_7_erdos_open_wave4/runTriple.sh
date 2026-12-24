#!/usr/bin/env bash
set -euo pipefail
cd "$W"
source env.sh
export LEAN_PATH="$W/check2:$(cat path)"
cp Triples.lean "$S/Triples.lean"
cd "$S"
date -u
lean -DwarningAsError=true -j2 -o "$W/check2/Triples.olean" Triples.lean
date -u
"$HOME/.local/bin/leanchecker" -v Triples > "$W/verbose3.log" 2>&1 &
v=$!
"$HOME/.local/bin/leanchecker" --fresh Triples > "$W/fresh3.log" 2>&1 &
f=$!
wait "$v"
echo 'Replay with imports passed'
date -u
wait "$f"
echo 'Fresh replay passed'
date -u
