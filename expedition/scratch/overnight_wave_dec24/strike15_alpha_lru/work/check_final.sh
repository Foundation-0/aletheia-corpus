set -euo pipefail
here=$PWD
cd /tmp/wt_strike15_alpha_lru_gpu/tools/alpha-lru-layer2
sha256sum -c SHA256SUMS
python3 -I -B verify_results.py
python3 -I -O -B -W error verify_results.py
python3 -I -B - <<'PY'
import json,sys
sys.path.insert(0,'.')
from verify_results import audit,REPORT
for key in ('local_bits','bpb','macro_scored','flops','header_bits','local_scored','seed'):
    r=json.loads(REPORT.read_text())['budgets'][0]
    r['runs'][-1][key]+=1
    try: audit(r,64,171136)
    except ValueError as e:print('detected', key, e)
    else:raise RuntimeError(key)
PY
bash -n run_guarded.sh
python3 -I -B - <<'PY'
import pathlib
for p in pathlib.Path().glob("*.py"):
    compile(p.read_text(),p.name,"exec")
PY
cd ../..
python3 -B scripts/check_lanes.py
python3 -B scripts/check_test_coverage.py
git diff --check origin/main
git status --porcelain
