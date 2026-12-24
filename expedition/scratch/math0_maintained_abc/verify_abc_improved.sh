#!/usr/bin/env bash
set -euo pipefail
WT="/tmp/wt_math0_abc_improved/studies/abc-improved"
OUT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_maintained_abc/VERIFY_OUTPUT.txt"
BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
export LEAN_PATH="/tmp/abc_improved_olean:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
export LEAN="$LEAN_SYSROOT/bin/lean"
export LC="$LEAN_SYSROOT/bin/leanchecker"

{
  echo "=== 1. Compiled modules in /tmp/abc_improved_olean ==="
  find /tmp/abc_improved_olean -name "*.olean" | sort

  echo "=== 2. leanchecker -v on every module (max 2 parallel slots, timeout 240s) ==="
  find /tmp/abc_improved_olean -name "*.olean" | sort | xargs -n 1 -P 2 -I {} bash -c '
    f="$1"
    rel="${f#/tmp/abc_improved_olean/}"
    mod="${rel%.olean}"
    mod="${mod//\//.}"
    tmp="/tmp/lc_${mod}.out"
    if timeout 240 "$LC" -v "$mod" >"$tmp" 2>&1; then
      echo "  PASS leanchecker -v $mod"
    else
      rc=$?
      echo "  FAIL/TIMEOUT (rc=$rc) leanchecker -v $mod: $(tail -n 2 "$tmp")"
    fi
    rm -f "$tmp"
  ' _ {}

  echo "=== 3. sorry/admit/axiom/native_decide/unsafe scan ==="
  rg -n '\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b' "$WT/lean" || echo "  ZERO_FORBIDDEN_TOKENS"

  echo "=== 4a. #print axioms check on AbcImproved ==="
  python3 -I -B - << 'PY'
import glob, re, os
root = "/tmp/wt_math0_abc_improved/studies/abc-improved/lean"
def build_check(prefix_tuple, out_path):
    mods = []
    lines = []
    for p in sorted(glob.glob(root + "/**/*.lean", recursive=True)):
        rel = os.path.relpath(p, root)[:-5].replace("/", ".")
        if not (rel in prefix_tuple or any(rel.startswith(px + ".") for px in prefix_tuple)):
            continue
        mods.append(rel)
        txt = open(p).read()
        ns = []
        for m in re.finditer(r"^\s*(?:namespace\s+([A-Za-z0-9_.]+)|end\s+([A-Za-z0-9_.]+)|(?:theorem|lemma)\s+([A-Za-z0-9_']+))", txt, re.M):
            if m.group(1):
                ns.append(m.group(1))
            elif m.group(2):
                if ns: ns.pop()
            elif m.group(3):
                name = ".".join(ns + [m.group(3)]) if ns else m.group(3)
                if not m.group(3).startswith("_"):
                    lines.append((rel, name))
    with open(out_path, "w") as f:
        for m in mods:
            f.write(f"import {m}\n")
        seen = set()
        for rel, name in lines:
            if name not in seen:
                if rel == "AbcImproved" or rel.startswith("Effective.") or rel.startswith("Consequences.") or name.endswith("abc_explicit_sharp"):
                    seen.add(name)
                    f.write(f"#print axioms {name}\n")

build_check(("AbcImproved",), "/tmp/check_abc_improved_core_axioms.lean")
build_check(("Effective", "Consequences"), "/tmp/check_abc_improved_eff_axioms.lean")
PY
  "$LEAN" /tmp/check_abc_improved_core_axioms.lean 2>&1 || true
  echo "=== 4b. #print axioms check on Effective + Consequences ==="
  "$LEAN" /tmp/check_abc_improved_eff_axioms.lean 2>&1 || true

  echo "=== 5. Python 3x R4 check on scripts/ ==="
  for py in "$WT"/scripts/*.py; do
    [ -e "$py" ] || continue
    echo "  Script: $(basename "$py")"
    python3 -I -B "$py" >/dev/null && echo "    -I -B PASS"
    python3 -I -O -B "$py" >/dev/null && echo "    -I -O -B PASS"
    python3 -I -B -W error "$py" >/dev/null && echo "    -I -B -W error PASS"
  done
  rg -n '^\s*assert\b' "$WT/scripts" || echo "  ZERO_BARE_ASSERTS"

  echo "=== 6. Leak scan across studies/abc-improved (excluding .lake) ==="
  rg -n -i --glob '!.lake/**' '[REDACTED_SECRET:unix_home_path]|LPI-|SOP-|CS-[0-9]|W2-|EXP-|astra|mistral|claude|gemini|codex|\bvibe\b|qwen|aletheia' "$WT" || echo "  ZERO_LEAKS"
} > "$OUT" 2>&1

echo "DONE_VERIFY_ABC_IMPROVED"
