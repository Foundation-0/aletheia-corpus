#!/usr/bin/env bash
# Reproduce the whole independent audit. CPU-only, no bytecode cache.
set -u
AUD="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DEL="$(dirname "$AUD")/deliverable"
export CUDA_VISIBLE_DEVICES=""
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C
TC="${LEAN_TOOLCHAIN:-[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.36.0}"
mkdir -p "$AUD/logs"
rc=0

echo "### 1. deliverable manifest"
(cd "$DEL" && sha256sum -c SHA256SUMS) > "$AUD/logs/sha256sum_c.log" 2>&1 || rc=1
tail -1 "$AUD/logs/sha256sum_c.log"
grep -c ': OK$' "$AUD/logs/sha256sum_c.log"

echo "### 2. deliverable's own suite"
(cd "$DEL" && python3 -I -B run_all.py) > "$AUD/logs/run_all.log" 2>&1 || rc=1
tail -1 "$AUD/logs/run_all.log"

echo "### 3. independent verifier under three Python flag sets"
i=0
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  i=$((i+1))
  # shellcheck disable=SC2086
  python3 $flags "$AUD/audit_line_even_34.py" > "$AUD/logs/verifier_$i.log" 2>&1 || rc=1
  echo "flags [$flags] -> $(tail -1 "$AUD/logs/verifier_$i.log")"
done
if cmp -s "$AUD/logs/verifier_1.log" "$AUD/logs/verifier_2.log" &&
   cmp -s "$AUD/logs/verifier_1.log" "$AUD/logs/verifier_3.log"; then
  echo "3-flag byte-identical parity: OK"
else
  echo "3-flag byte-identical parity: MISMATCH"; rc=1
fi
sha256sum "$AUD/logs/verifier_1.log" "$AUD/logs/verifier_2.log" "$AUD/logs/verifier_3.log"

echo "### 4. isolated Lean compile + fresh kernel replay"
if [ -x "$TC/bin/lean" ] && [ -f "$AUD/lean_replay/LEAN_PATH.txt" ]; then
  R="$AUD/lean_replay"
  cp "$DEL/LineEven34.lean" "$R/LineEven34.lean"
  export LEAN_PATH="$R:$(cat "$R/LEAN_PATH.txt")"
  (cd "$R" && "$TC/bin/lean" -j4 -o "$R/LineEven34.olean" LineEven34.lean) \
    > "$AUD/logs/lean_compile.log" 2>&1 || rc=1
  cat "$AUD/logs/lean_compile.log"
  sha256sum "$R/LineEven34.olean"
  (cd "$R" && "$TC/bin/leanchecker" --fresh -v LineEven34) \
    > "$AUD/logs/leanchecker.log" 2>&1 || rc=1
  echo "leanchecker exit=$? lines=$(wc -l < "$AUD/logs/leanchecker.log")"
  tail -3 "$AUD/logs/leanchecker.log"
else
  echo "Lean toolchain or LEAN_PATH.txt unavailable; skipping (reported as a caveat)"
fi

echo "### audit runner exit=$rc"
exit $rc
