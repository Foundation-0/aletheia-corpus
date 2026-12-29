#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
out=[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2
docs=(deliverable/README.md)
if grep -q '"verdict": "PROMOTE_V2"' deliverable/results/parity.json; then
    docs+=("$out/README.md")
fi
python3 -I -B run_local_write.py docs
grep -nPi '—|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay' "${docs[@]}" && exit 1
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict "${docs[@]}" 2>&1 | tee apros.log
grep -q '0 failure(s), 0 warning(s)' apros.log
if [[ "${1:-}" != docs ]]; then
    for mode in normal optimized warnings; do
        case $mode in normal) flags=();; optimized) flags=(-O);; warnings) flags=(-W error);; esac
        ./run_local_guard.sh "${flags[@]}" deliverable/test_invariants.py > "r4_$mode.log" 2>&1 || { tail -30 "r4_$mode.log"; exit 1; }
        tail -5 "r4_$mode.log"
        if [[ ${#docs[@]} == 2 ]]; then
            ./run_local_guard.sh "${flags[@]}" "$out/test_cpu.py" > "cpu_$mode.log" 2>&1
            tail -2 "cpu_$mode.log"
        fi
    done
fi
python3 -I -B - <<'PY'
from pathlib import Path
import json,re
def check(t):
    if not t:
        raise ValueError("failed receipt")
r=Path("deliverable/results")
promote=json.loads((r/"parity.json").read_text())["verdict"]=="PROMOTE_V2"
names=["start","scalar","adaptive","second","selection","evaluation","reload"]+["decode_"+k for k in ("1_A","1_BEST","2_BEST","2_A","3_A","3_BEST")]+(["release_gpu"] if promote else [])
records={}
for name in names:
    log=Path("run_"+name+".log").read_text()
    post=int(log.strip().split("post_exit_mib=")[-1])
    check(0<=post<50 and "cleanup_bytes 0" in log)
    if name!="release_gpu":
        check(json.loads((r/(name+".json")).read_text())["cleanup_bytes"]==0)
    records[name]=dict(cleanup_bytes=0,post_exit_mib=post)
(r/"cleanup.json").write_text(json.dumps(records,indent=2)+"\n")
for mode in ("normal","optimized","warnings"):
    log=Path("r4_"+mode+".log").read_text()
    check("Ran 15 tests" in log and "\nOK\n" in log)
    if promote:
        cpu=Path("cpu_"+mode+".log").read_text()
        check("Verified 439 tensors" in cpu)
        log+="\n"+cpu
    (r/("tests_"+mode+".log")).write_text(log)
PY
./run_local_guard.sh run_local_check.py --seal | tee manifest.log
python3 -I -B run_local_write.py report
wc -l ASTRA_GPU_STRIKE20_REPORT.md
