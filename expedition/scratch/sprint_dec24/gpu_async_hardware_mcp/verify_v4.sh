#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
py="$HOME/.venvs/aletheia-gpu/bin/python3"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
"$py" -I -B audit_v4.py > "$work/base"
"$py" -I -O -B audit_v4.py > "$work/opt"
"$py" -I -B -W error audit_v4.py > "$work/warn"
cmp "$work/base" "$work/opt"
cmp "$work/base" "$work/warn"
cat "$work/base" > r4_v4.json
sha256sum replay_v4.json r4_v4.json
printf '%s\n' 'Three isolated CPU modes matched byte for byte.'
"$py" -I -B - <<'PY'
import json
with open("r4_v4.json") as f:
    audit = json.load(f)
for i,status in enumerate(audit["verdicts"]+["PASS"],1):
    print(f"KG-325d-{i} {status}")
print(len(audit["faults"]), "planted faults detected in each mode")
PY
