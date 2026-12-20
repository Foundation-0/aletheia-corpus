#!/usr/bin/env bash
set -euo pipefail
DIR="$HOME/Projects/expedition/scratch/lpi163_daze_full_paper"
OUT="$DIR/DAZE_VERIFY_DUMP.txt"
BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
export LEAN_PATH="$DIR:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
LEAN="$LEAN_SYSROOT/bin/lean"
LC="$LEAN_SYSROOT/bin/leanchecker"
PYGPU="$HOME/.venvs/aletheia-gpu/bin/python3"

{
  echo "=== 1. Files in lpi163_daze_full_paper ==="
  ls -la "$DIR"

  echo "=== 2. leanchecker -v on compiled DAZE .olean modules ==="
  if [ -f "$DIR/DazeCounting.lean" ] && [ ! -f "$DIR/DazeCounting.olean" ]; then
    "$LEAN" -o "$DIR/DazeCounting.olean" "$DIR/DazeCounting.lean" >/tmp/daze_counting_build.out 2>&1 && echo "  BUILT DazeCounting.olean" || echo "  BUILD_FAIL DazeCounting: $(tail -n 3 /tmp/daze_counting_build.out)"
  fi
  for mod in DazeSchurDichotomy DazeContinuumSeam DazeCounting; do
    if [ -f "$DIR/$mod.olean" ]; then
      if timeout 60 "$LC" -v "$mod" >/tmp/daze_lc.out 2>&1; then
        echo "  PASS leanchecker -v $mod"
      else
        rc=$?
        echo "  FAIL/TIMEOUT (rc=$rc) leanchecker -v $mod: $(tail -n 3 /tmp/daze_lc.out)"
      fi
    else
      echo "  MISSING_OLEAN $mod"
    fi
  done

  echo "=== 3. Forbidden token scan on DAZE .lean files ==="
  rg -n '\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b' "$DIR/DazeSchurDichotomy.lean" "$DIR/DazeContinuumSeam.lean" "$DIR/DazeCounting.lean" 2>/dev/null || echo "  ZERO_FORBIDDEN_TOKENS"

  echo "=== 4. #print axioms for DazeSchurDichotomy and DazeContinuumSeam ==="
  python3 -I -B - "$DIR" << 'PY'
import sys, re, os
d = sys.argv[1]
for mod in ("DazeSchurDichotomy", "DazeContinuumSeam"):
    p = os.path.join(d, mod + ".lean")
    if not os.path.exists(p):
        continue
    txt = open(p).read()
    ns = []
    names = []
    for m in re.finditer(r"^\s*(?:namespace\s+([A-Za-z0-9_.]+)|end\s+([A-Za-z0-9_.]+)|(?:theorem|lemma)\s+([A-Za-z0-9_']+))", txt, re.M):
        if m.group(1):
            ns.append(m.group(1))
        elif m.group(2):
            if ns: ns.pop()
        elif m.group(3):
            nm = ".".join(ns + [m.group(3)]) if ns else m.group(3)
            if not m.group(3).startswith("_") and nm not in names:
                names.append(nm)
    out = f"/tmp/check_{mod}_axioms.lean"
    with open(out, "w") as f:
        f.write(f"import {mod}\n")
        for nm in names:
            f.write(f"#print axioms {nm}\n")
    print(f"Prepared {out} ({len(names)} theorems/lemmas)")
PY
  for mod in DazeSchurDichotomy DazeContinuumSeam; do
    if [ -f "/tmp/check_${mod}_axioms.lean" ]; then
      echo "--- Axioms: $mod ---"
      "$LEAN" "/tmp/check_${mod}_axioms.lean" 2>&1 || true
    fi
  done

  echo "=== 5. Run daze_w_selberg_probe.py (3x R4) ==="
  if [ -f "$DIR/daze_w_selberg_probe.py" ]; then
    rg -n '^\s*assert\b' "$DIR/daze_w_selberg_probe.py" || echo "  ZERO_BARE_ASSERTS"
    PYBIN="python3"
    if ! python3 -I -B "$DIR/daze_w_selberg_probe.py" >/tmp/daze_probe.out 2>&1; then
      if [ -x "$PYGPU" ]; then
        PYBIN="$PYGPU"
      fi
    fi
    echo "  Using python: $PYBIN"
    if "$PYBIN" -I -B "$DIR/daze_w_selberg_probe.py" >"$DIR/daze_w_selberg_probe.out" 2>&1; then
      echo "  -I -B PASS"
      "$PYBIN" -I -O -B "$DIR/daze_w_selberg_probe.py" >/dev/null 2>&1 && echo "  -I -O -B PASS" || echo "  -I -O -B FAIL"
      "$PYBIN" -I -B -W error "$DIR/daze_w_selberg_probe.py" >/dev/null 2>&1 && echo "  -I -B -W error PASS" || echo "  -I -B -W error FAIL"
      echo "--- Probe Output (head 60) ---"
      head -n 60 "$DIR/daze_w_selberg_probe.out"
    else
      echo "  PROBE_FAIL:"
      tail -n 30 "$DIR/daze_w_selberg_probe.out"
    fi
  fi

  echo "=== 6. Extract Fable 5.2 synthesis text from daze_unified_fable52_r2.log ==="
  python3 -I -B - "$DIR/daze_unified_fable52_r2.log" "$DIR/fable52_r2_extracted_text.md" << 'PY'
import sys, json
inp, outp = sys.argv[1], sys.argv[2]
chunks = []
with open(inp, errors="replace") as f:
    for line in f:
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except Exception:
            continue
        if obj.get("type") == "assistant":
            msg = obj.get("message", {})
            for blk in msg.get("content", []):
                if blk.get("type") == "text" and blk.get("text", "").strip():
                    chunks.append(blk["text"].strip())
                elif blk.get("type") == "thinking" and len(blk.get("thinking", "").strip()) > 300:
                    chunks.append("<!-- THINKING -->\n" + blk["thinking"].strip())
                elif blk.get("type") == "tool_use" and blk.get("name") in ("Write", "Edit"):
                    inp_d = blk.get("input", {})
                    fp = inp_d.get("file_path", "")
                    if fp.endswith(".md"):
                        chunks.append(f"\n<!-- TOOL {blk['name']} {fp} -->\n" + str(inp_d.get("content", inp_d.get("new_string", ""))))
with open(outp, "w") as out:
    out.write("\n\n---\n\n".join(chunks))
print(f"Extracted {len(chunks)} text/md blocks -> {outp} ({sum(len(c) for c in chunks)} bytes)")
PY
} > "$OUT" 2>&1
echo "DONE_VERIFY_DAZE"
