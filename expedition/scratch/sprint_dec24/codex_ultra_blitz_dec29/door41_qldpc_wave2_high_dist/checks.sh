#!/bin/bash
set -eu
source env.sh
export BASE=pin/main PR_AUTHOR=ahrazzle
mode=$1; shift
for slug in "$@";do
(
 r=$PWD/receipts/$slug
 body=$PWD/drafts/$slug.md
 code=codes/$slug.json
 cd ".runs/$slug"
 runcheck(){
  local name=$1 rc=0;shift
  printf '%q ' "$@" >"$r/$name.cmd";echo >>"$r/$name.cmd"
  "$@" >"$r/$name.log" 2>&1 || rc=$?
  echo "$rc" >"$r/$name.rc"
  echo "$slug $name rc=$rc $(date -u +%T)"
  if [ "$rc" != 0 ];then tail -8 "$r/$name.log" |cut -c1-250;fi
 }
 case $mode in
 data)
  ulimit -v 600000
  runcheck verify "$py" verify/qldpc_verify.py "$code"
  runcheck circuit "$py" verify/circuit_verify.py "$code"
  runcheck integrity "$py" verify/check_validator_integrity.py
  runcheck authorship "$py" verify/check_authorship.py --author ahrazzle --base pin/main
  runcheck blobs "$py" verify/check_added_blobs.py --base pin/main
  runcheck tree "$py" verify/check_tree_consistency.py
  runcheck orphans "$py" verify/check_orphans.py
  runcheck budget "$py" verify/check_size_budget.py
  runcheck certs "$py" verify/check_certs.py
  runcheck prose "$py" verify/check_prose.py --body-file "$body" --base pin/main --pr-author ahrazzle
  runcheck format "$py" verify/check_codes_format.py --base pin/main
  runcheck scope "$py" verify/check_submission_scope.py --base pin/main
  runcheck budget_ci "$py" verify/ci_gate_budget.py pin/main
  runcheck replay "$py" verify/replay_proofs.py "$slug" --json
  ;;
 board)
  ulimit -v 1820000
  runcheck verify_all "$py" verify/verify_all.py --ler-base pin/main --circuit-base pin/main --jobs 1 --circuit-jobs 1
  ;;
 pr)
  runcheck duplicates "$py" verify/check_pr_duplicates.py --base pin/main --repo "$repo" --pr-number 2147483647
  runcheck frontier "$py" verify/check_frontier.py --base pin/main --enforce --repo "$repo" --pr-number 2147483647
  ;;
 esac
)
done
