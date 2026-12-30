#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
py=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
mkdir -p checks
run_mode() {
    local mode=$1
    shift
    "$py" "$@" pilot_stage1.py --dry-run >"checks/$mode.json" 2>"checks/$mode.err"
    test ! -s "checks/$mode.err"
    cmp checks/normal.json "checks/$mode.json"
}
run_mode normal -I -B
run_mode optimized -I -O -B
run_mode warnings -I -B -W error
"$py" -I -B -W error zoo_replay.py --fixtures >checks/zoo.json
"$py" -I -B -W error check_alternatives.py | cmp - alternatives.json
"$py" -I -B -W error - <<'PY'
import ast, json, pathlib
for src in pathlib.Path('.').glob('*.py'):
    if any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(src.read_bytes()))):
        raise SystemExit('bare assert in ' + str(src))
d = json.loads(pathlib.Path('checks/normal.json').read_bytes())
if d['status'] != 'DRY_RUN_PASS' or d['device'] != 'cpu' or not d['parity']['matched']:
    raise SystemExit('invalid receipt')
print('three identical CPU modes, no stderr, no bare asserts')
PY
sha256sum stage1.json pilot_stage1.py checks/*.json
