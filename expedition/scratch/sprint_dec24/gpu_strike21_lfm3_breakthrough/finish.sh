#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
eval "$(grep '^export RELEASE_DIR' guard.sh)"
docs=(deliverable/README.md)
if test -d "$RELEASE_DIR"; then docs+=("$RELEASE_DIR/README.md"); fi
./cpu.sh ../../../scripts/verify_apros_gate.py --dupes --strict "${docs[@]}" | tee apros.log
grep -q '0 failure(s), 0 warning(s)' apros.log
if [[ "${1:-}" != seal ]]; then
    for mode in normal optimized warnings; do
        case $mode in normal) flags=();; optimized) flags=(-O);; warnings) flags=(-W error);; esac
        ./cpu.sh "${flags[@]}" deliverable/test_cpu.py >"r4_$mode.log" 2>&1 || { tail -35 "r4_$mode.log"; exit 1; }
        tail -4 "r4_$mode.log"
        if test -d "$RELEASE_DIR"; then
            ./cpu.sh "${flags[@]}" "$RELEASE_DIR/test_cpu.py" >"cpu_$mode.log" 2>&1
            tail -2 "cpu_$mode.log"
        fi
    done
fi
./cpu.sh - <<'PY'
import sys,json,os
from pathlib import Path
d=Path("deliverable").resolve()
sys.path.insert(0,str(d))
from freeze import verify,STAGES,RES
def check(t):
    if not t:raise ValueError("invalid receipt")
check(verify()==json.loads((RES/"audit.json").read_text())["freeze"])
promote=Path(os.environ["RELEASE_DIR"]).exists()
names=list(STAGES)+["evaluation"]
if (RES/"parity.json").exists():
    names+=["reload"]+["decode_"+k for k in ("1_A","1_BEST","2_BEST","2_A","3_A","3_BEST")]
if promote:names+=["release_gpu"]
records={}
for n in names:
    log=Path("run_"+n+".log").read_text()
    post=int(log.strip().split("post_exit_mib=")[-1])
    check(0<=post<50 and "cleanup_bytes 0" in log)
    if n!="release_gpu":
        check(json.loads((RES/(n+".json")).read_text())["cleanup_bytes"]==0)
    records[n]=dict(cleanup_bytes=0,post_exit_mib=post)
(RES/"cleanup.json").write_text(json.dumps(records,indent=2)+"\n")
for mode in ("normal","optimized","warnings"):
    log=Path("r4_"+mode+".log").read_text()
    check("Ran 15 tests" in log and "\nOK\n" in log)
    if promote:
        cpu=Path("cpu_"+mode+".log").read_text()
        check("Verified 439 tensors" in cpu)
        log+="\n"+cpu
    (RES/("tests_"+mode+".log")).write_text(log)
print(len(records),"GPU stages")
PY
./cpu.sh seal.py --seal | tee manifest.log
