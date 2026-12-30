#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
toolchain="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin"
export PATH="$toolchain:$PATH" LC_ALL=C LEAN_PATH="$PWD" TMPDIR="$PWD"
unset LEAN_SYSROOT
{
  "$toolchain/lean" --version
  cmp <(cat SharpEffectiveABCHall.lean; tail -n +2 Cone.lean) SharpEffectiveABCHallAndCone.lean
  for module in SharpEffectiveABCHall SharpEffectiveABCHallAndCone; do
    echo "lean -j4 -DwarningAsError=true -o $module.olean $module.lean"
    "$toolchain/lean" -j4 -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.axioms.txt"
    echo 'compile RC=0'
    python3 -I -B - "$module" <<'PY'
from pathlib import Path
from collections import Counter
import re
import sys
name = sys.argv[1]
s = Path(name+'.lean').read_text(encoding='utf8')
if re.findall(r'^import .*',s,re.M)!=['import Init'] or 'set_option autoImplicit false' not in s:
    raise ValueError('import boundary')
if re.search(r'\b(sorry|admit|sorryAx|opaque|axiom|unsafe|native_decide|extern|implemented_by|run_cmd)\b',s):
    raise ValueError('forbidden token')
names=[]
for line in s.splitlines():
    if line.startswith('namespace '):
        ns=line.split()[1]
    if line.startswith('theorem '):
        names.append(ns+'.'+line.split()[1])
if len(set(names))!=len(names) or names!=re.findall(r'^#print axioms (.+)$',s,re.M):
    raise ValueError('audit coverage')
lines=Path(name+'.axioms.txt').read_text(encoding='utf8').splitlines()
used=Counter()
for t,l in zip(names,lines,strict=True):
    if l==f"'{t}' does not depend on any axioms":
        used['none']+=1
        continue
    m=re.fullmatch(r"'"+re.escape(t)+r"' depends on axioms: \[(.+)\]",l)
    if not m or set(m[1].split(', '))-{'propext','Quot.sound','Classical.choice'}:
        raise ValueError(l)
    used[m[1]]+=1
print(len(names),'theorems, no custom axioms, all printed',dict(used))
PY
    echo "leanchecker --fresh -v $module"
    "$toolchain/leanchecker" --fresh -v "$module"
    echo 'leanchecker --fresh RC=0'
  done
} 2>&1 | tee LEAN_RECEIPT.txt
