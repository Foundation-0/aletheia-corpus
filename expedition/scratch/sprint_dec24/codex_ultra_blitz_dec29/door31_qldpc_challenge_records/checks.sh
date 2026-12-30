#!/bin/bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHON_CPU_COUNT=2 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=2
export PATH="$PWD/.bin:$PATH" QLDPC_BOARD_CACHE="$PWD/.cli-memo" BASE=pin/main PR_AUTHOR=ahrazzle UV_FROZEN=1
base=$PWD
slug=$1
r=$PWD/receipts/$slug
py=$PWD/official/.venv/bin/python
code=codes/$slug.json
body="$base/drafts/$slug.md"
cd ".runs/$slug"
runcheck(){
 local label=$1
 shift
 printf '%q ' "$@" >"$r/$label.cmd"
 echo >> "$r/$label.cmd"
 local status=0
 "$@" >"$r/$label.log" 2>&1 || status=$?
 echo "$status" >"$r/$label.rc"
 echo "$slug $label $status"
}
case "$2" in
gate)
 runcheck gate "$py" -u "$base/.trusted/verify/gate_changed.py" --code-root "$PWD" pin/main --pr-author ahrazzle --receipt-dir "$r/gate-receipt"
 ;;
trusted)
 runcheck trusted "$py" -u "$base/.trusted/verify/gate_changed.py" --code-root "$PWD" pin/main --pr-author ahrazzle --receipt-dir "$r/trusted-receipt"
 ;;
preflight)
 runcheck preflight "$py" -u cli/qldpc.py preflight --body-file "$body" --base-ref pin/main
 ;;
pr)
 # A local candidate is later than all live PRs. There is no remote PR.
 runcheck duplicates "$py" verify/check_pr_duplicates.py --base pin/main --repo unitaryfoundation/qldpc-challenge --pr-number 2147483647
 runcheck frontier "$py" verify/check_frontier.py --base pin/main --enforce --repo unitaryfoundation/qldpc-challenge --pr-number 2147483647
 ;;
data)
 runcheck verify "$py" verify/qldpc_verify.py "$code"
 runcheck circuit "$py" verify/circuit_verify.py "$code"
 runcheck milp "$py" verify/certify.py "$code"
 runcheck integrity "$py" verify/check_validator_integrity.py
 runcheck authorship "$py" verify/check_authorship.py --author ahrazzle --base pin/main
 runcheck blobs "$py" verify/check_added_blobs.py --base pin/main
 runcheck tree "$py" verify/check_tree_consistency.py
 runcheck orphans "$py" verify/check_orphans.py
 runcheck budget "$py" verify/check_size_budget.py
 runcheck certs "$py" verify/check_certs.py
 runcheck prose "$py" verify/check_prose.py --body-file "$body" --base pin/main --pr-author ahrazzle
 runcheck verify_all "$py" verify/verify_all.py --ler-base pin/main --circuit-base pin/main --jobs 1 --circuit-jobs 2
 ;;
esac
