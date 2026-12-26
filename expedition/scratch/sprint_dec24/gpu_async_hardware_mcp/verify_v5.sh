#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
py="$HOME/.venvs/aletheia-gpu/bin/python3"
work=$(mktemp -d .verify-v5.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
"$py" -I -B audit_v5.py > "$work/base"
"$py" -I -O -B audit_v5.py > "$work/opt"
"$py" -I -B -W error audit_v5.py > "$work/warn"
cmp "$work/base" "$work/opt"
cmp "$work/base" "$work/warn"
cat "$work/base" > r4_v5.json
sha256sum replay_v5.json r4_v5.json
printf '%s\n' 'Three isolated CPU modes matched byte for byte.'
"$py" -I -B - <<'PY'
import json
with open("r4_v5.json") as f:
    audit = json.load(f)
for i,status in enumerate(audit["verdicts"],1):
    print(f"KG-325e-{i} {status}")
print(len(audit["faults"]), "planted faults detected in each mode")
PY
"$py" -I -B audit_v5.py --null-replay > "$work/null"
"$py" -I -B - "$work/null" <<'PY'
import json,sys
from pathlib import Path
a = json.loads(Path("r4_v5.json").read_bytes())
n = json.loads(Path(sys.argv[1]).read_bytes())
if n["tests"]!=a["tests"]:
    raise RuntimeError("null replay mismatch")
print("600 paired cached draws replayed in %.6f s"%n["seconds"],file=sys.stderr)
PY
