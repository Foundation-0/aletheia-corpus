#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
measure() {
    local name=$1
    shift
    ./run_local_guard.sh "$@" >"run_$name.log" 2>&1 || { tail -24 "run_$name.log"; return 1; }
    tail -3 "run_$name.log"
}
case "${1:-all}" in
    all)
        measure selection deliverable/choose.py
        measure freeze deliverable/freeze.py
        (cd deliverable && sha256sum -c results/freeze.sha256)
        python3 -I -B - <<'PY'
from pathlib import Path
import json
p=next(Path("..").glob("gpu_strike19*/deliverable/results"))
out={}
for arm,key in [("A","A"),("v1","S+R"),("M2","M2")]:
    ref=json.loads((p/(key+".json")).read_text())
    out[arm]={k:r["kl"] for k,r in ref.items()}
Path("deliverable/reference.json").write_text(json.dumps(out,indent=2)+"\n")
PY
        ;&
    evaluation)
        measure evaluation deliverable/evaluate.py
        ;&
    audit)
        measure audit deliverable/audit.py
        measure candidate deliverable/candidate.py
        ;&
    reload)
        measure reload deliverable/cold.py reload
        ;&
    decode)
        for n in 1_A 1_BEST 2_BEST 2_A 3_A 3_BEST; do
            measure decode_$n deliverable/cold.py decode_$n
        done
        ;&
    parity)
        measure parity deliverable/parity.py
        if grep -q '"verdict": "PROMOTE_V2"' deliverable/results/parity.json; then
            measure stage deliverable/stage.py
            measure release_gpu [REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/verify_gpu.py
        fi ;;
esac
