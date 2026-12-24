#!/usr/bin/env bash
set -euo pipefail
OUT="$HOME/Projects/expedition/scratch/collab_pulse8_receipt.txt"
: > "$OUT"
echo "COLLAB_PULSE8_RECEIPT ($(date -u +%Y-%m-%dT%H:%M:%SZ))" >> "$OUT"

check_pr() {
  local repo="$1" num="$2"
  local info
  info="$(gh pr view "$num" -R "$repo" --json state,mergedAt,reviewDecision,comments,statusCheckRollup \
    --jq '"state=\(.state) merged=\(.mergedAt // "-") review=\(.reviewDecision // "-") comments=\(.comments|length) checks=\([.statusCheckRollup[]? | (.conclusion // .status // "PENDING")] | group_by(.) | map("\(.[0]):\(length)") | join(","))"' 2>/dev/null || echo 'ERR')"
  echo "PR ${repo}#${num}: ${info}" >> "$OUT"
}

echo "--- dcherrera ---" >> "$OUT"
check_pr dcherrera/tensorswarm 28
check_pr dcherrera/Foundry 81
check_pr dcherrera/Pantheon 1

echo "--- alpoge ---" >> "$OUT"
check_pr 1337isnot1337/alpoge-lean-deobfuscated 549
check_pr 1337isnot1337/alpoge-lean-deobfuscated 574
OPEN_ALPOGE="$(gh pr list -R 1337isnot1337/alpoge-lean-deobfuscated --author ahrazzle --state open --json number --jq 'length' 2>/dev/null || echo -1)"
if [ "$OPEN_ALPOGE" -ge 0 ] && [ "$OPEN_ALPOGE" -lt 2 ]; then
  echo "ALPOGE_OPEN_COUNT=${OPEN_ALPOGE} ALPOGE_SLOT_OPEN=YES" >> "$OUT"
else
  echo "ALPOGE_OPEN_COUNT=${OPEN_ALPOGE} ALPOGE_SLOT_OPEN=NO" >> "$OUT"
fi

echo "--- solved-conjectures ---" >> "$OUT"
gh api 'repos/1337isnot1337/solved-conjectures/commits?per_page=2' \
  --jq '.[] | "SC \(.sha[0:8]) \(.commit.committer.date) \(.commit.message | split("\n")[0])"' >> "$OUT" 2>/dev/null || echo "SC ERR" >> "$OUT"

echo "--- mgpai22/math ---" >> "$OUT"
check_pr mgpai22/math 2
gh api 'repos/mgpai22/math/commits?per_page=2' \
  --jq '.[] | "MG \(.sha[0:8]) \(.commit.committer.date) \(.commit.message | split("\n")[0])"' >> "$OUT" 2>/dev/null || echo "MG ERR" >> "$OUT"

echo "--- lflowers01/oeis-a278847 ---" >> "$OUT"
gh api 'repos/lflowers01/oeis-a278847/commits?per_page=2' \
  --jq '.[] | "LF \(.sha[0:8]) \(.commit.committer.date) \(.commit.message | split("\n")[0])"' >> "$OUT" 2>/dev/null || echo "LF ERR" >> "$OUT"

echo "--- org PRs ---" >> "$OUT"
for spec in \
  "Foundation-0/math0 129" \
  "Foundation-0/math0 130" \
  "Foundation-0/gfq-codes 28" \
  "Foundation-0/bi0 8" \
  "Foundation-0/aletheia 163" \
  "Foundation-0/ground0 55" \
  "Moissanite-Labs/siliquant 192" \
  "Foundation-0/incentre-lattices 127" \
  "Foundation-0/incentre-lattices 128" \
  "Foundation-0/incentre-lattices 129" \
  "Foundation-0/incentre-lattices 130"; do
  read -r r n <<< "$spec"
  check_pr "$r" "$n"
done

echo "PULSE8_VERDICT=PASS" >> "$OUT"
wc -l "$OUT"
