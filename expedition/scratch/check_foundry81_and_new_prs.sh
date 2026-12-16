#!/usr/bin/env bash
set -uo pipefail
echo "=== dcherrera/Foundry#81 FULL comment ==="
gh pr view 81 --repo dcherrera/Foundry --json headRefName,comments --jq '"BRANCH=" + .headRefName, (.comments[] | "\(.author.login) (\(.createdAt)):\n\(.body)\n---")' 2>/dev/null
echo "=== newest org PRs ==="
for spec in Foundation-0/math0:131 Foundation-0/math0:132 Moissanite-Labs/siliquant:193 Foundation-0/quotient-lp-bounds:17; do
  repo="${spec%:*}"; num="${spec#*:}"
  gh pr view "$num" --repo "$repo" --json state,reviewDecision,statusCheckRollup --jq "\"$repo#$num state=\(.state) rev=\(.reviewDecision // \"-\") checks=\([.statusCheckRollup[]? | .conclusion // .status] | group_by(.) | map(\"\(.[0]):\(length)\") | join(\",\"))\"" 2>/dev/null || echo "$repo#$num ERR"
done
echo "=== alpoge recent prompts ==="
ls -1t "$HOME/Projects/expedition/scratch/"*alpoge* 2>/dev/null | head -n 10
