#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for study in "$@"; do
  for mode in warm cold; do
    dest=receipts/${study}_${mode}
    if [[ ! -f $dest.json ]]; then
      ./guard.sh braid2.py "$study" "$mode" > "$dest.log" 2>&1 || { tail -30 "$dest.log"; exit 1; }
      tail -7 "$dest.log"
    fi
  done
  python3 -I -B - "$study" <<'PY'
from pathlib import Path
import json,sys
s=sys.argv[1]
a,b=[json.loads(Path('receipts',s+'_'+x+'.json').read_text())['result']['arms'] for x in ('warm','cold')]
if len(a)!=10 or not all(a[k]['logits']['sha256']==b[k]['logits']['sha256'] and b[k]['logits']['max_abs_diff']==0 for k in a): raise ValueError('cold mismatch')
for k in a: (Path('.cold')/s/k).unlink(missing_ok=True)
PY
done
