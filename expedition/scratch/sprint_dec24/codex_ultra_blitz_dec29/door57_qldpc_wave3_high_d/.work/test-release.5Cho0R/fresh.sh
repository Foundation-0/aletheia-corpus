#!/usr/bin/env bash
# Pin GitHub heads, recompute the live comparison and run staging checks locally.
set -euo pipefail
source env.sh
for i in 1 2 3 4; do
    if "$PYOFF" inventory.py refresh; then break; fi
    if [ "$i" = 4 ]; then exit 1; fi
done
"$PYOFF" inventory.py compare --all-css
base=$(python3 -c "import json; print(json.load(open('results/inventory/snapshot.json'))['main'])")
original=$(git -C "$UPSTREAM" rev-parse HEAD)
paths=(verify schema research/kit research/audits/leader_audit.py)
git -C .work/board/base.git diff --exit-code "$original" "$base" -- "${paths[@]}"
{
    echo "CLI verifier and audit checkout $original"
    echo "Leaderboard and staging checkout $base"
    for path in "${paths[@]}"; do
        echo "$path identical $(git -C .work/board/base.git rev-parse "$base:$path")"
    done
} >results/verifier_versions.txt
if [ ! -d .work/stage ]; then
    git -c checkout.workers=1 clone -nq --shared .work/board/base.git .work/stage
    git -C .work/stage remote set-url --push origin disabled://local
fi
git -C .work/stage -c checkout.workers=1 switch -q --detach "$base"
cp results/inventory/snapshot.json results/staging/snapshot.json
cp results/pareto_table.csv results/staging/pareto_table.csv
python3 writeups.py
"$PYOFF" boardcheck.py
"$PYOFF" stage.py
python3 audit.py > results/audit.txt
tail -1 results/audit.txt
python3 make_report.py
