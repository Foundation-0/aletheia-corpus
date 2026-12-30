#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"
cd "$build"
# Lib is resolved as one directory by Lean. Reuse the pinned stock objects
# read-only, and add the single missing SecondCoeff module in this directory.
python3 -I -B - "$A/.lake/build/lib/lean/Lib" <<'PY'
from pathlib import Path
import sys
root=Path(sys.argv[1])
for obj in sorted(root.rglob('*.olean')):
    if obj.name=='SecondCoeff.olean':
        continue
    dst=Path('Lib')/obj.relative_to(root)
    dst.parent.mkdir(parents=True,exist_ok=True)
    if not dst.is_symlink():
        dst.symlink_to(obj)
    if dst.resolve()!=obj.resolve():
        raise ValueError(dst)
PY
src=Lib/WittVector/SecondCoeff
git -C "$A" show "6b1a33c1a32933e35fb9584b09ac00f74f4eea16:src/$src.lean" > "$src.lean"
cmp "$A/src/$src.lean" "$src.lean"
test ! -L "$src.olean"
lean -j4 -o "$src.olean" "$src.lean" > SecondCoeff.log 2>&1 || { head -24 SecondCoeff.log; exit 1; }
echo "$src RC=0"
