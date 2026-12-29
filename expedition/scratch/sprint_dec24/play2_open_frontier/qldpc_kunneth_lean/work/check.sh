#!/usr/bin/env bash
# check.sh Module...  : build modules, then list choice-tainted constants
d="$(cd "$(dirname "$0")" && pwd)"
{ echo; cat "$d/Taint.lean"; } > /dev/null
python3 -I - "$d" "$@" <<'P'
import sys
d=sys.argv[1]; mods=sys.argv[2:]
t=open(d+"/Taint.lean").read()
open(d+"/T.lean","w").write("".join(f"import QldpcKunneth.{m}\n" for m in mods)+t+"".join(f"#tainted QldpcKunneth.{m}\n" for m in mods))
P
"$d/pool.sh" "lake build $(for m in "$@"; do echo -n "QldpcKunneth.$m "; done) 2>&1 | grep -v '^trace' | head -${N:-90}; [ \${PIPESTATUS[0]} = 0 ] && lake env lean ../work/T.lean 2>&1 | cut -c1-300 | head -60"
