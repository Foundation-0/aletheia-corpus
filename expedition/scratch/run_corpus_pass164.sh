#!/usr/bin/env bash
set -euo pipefail
CORPUS="[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus"
COMPILER="$CORPUS/tools/compile_aletheia_corpus.py"
RECEIPT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_pass164_receipt.txt"
APROS_FLAG=()
if [ -d "$HOME/.agents/skills/apros" ] && [ ! -d "$HOME/.gemini/config/skills/apros" ]; then
  APROS_FLAG=(--apros-skill-root "$HOME/.agents/skills/apros")
fi

# Reset back to origin/corpus-sync-123-dec08-harvest (c79595ce) while keeping our tools/compile_aletheia_corpus.py edit
git -C "$CORPUS" reset --mixed origin/corpus-sync-123-dec08-harvest >/dev/null
git -C "$CORPUS" checkout -- expedition torus-knot-analysis >/dev/null 2>&1 || true
git -C "$CORPUS" clean -fdq expedition torus-knot-analysis >/dev/null 2>&1 || true

PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$COMPILER" --include-torus --swarm-max-seq 7808 "${APROS_FLAG[@]}" >/tmp/corpus_p164_compile.out
PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$COMPILER" --include-torus --swarm-max-seq 7808 "${APROS_FLAG[@]}" --verify-only >/tmp/corpus_p164_v1.out
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B "$COMPILER" --include-torus --swarm-max-seq 7808 "${APROS_FLAG[@]}" --verify-only >/tmp/corpus_p164_v2.out
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error "$COMPILER" --include-torus --swarm-max-seq 7808 "${APROS_FLAG[@]}" --verify-only >/tmp/corpus_p164_v3.out

(cd "$CORPUS" && sha256sum -c SHA256SUMS > /tmp/corpus_pass164_sha.out)
SHA_LINES=$(wc -l < /tmp/corpus_pass164_sha.out)

SECRETS=$(python3 -I -B - "$CORPUS/SECRET_SCRUB_RECEIPT.json" << 'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
print(d.get("live_secrets_remaining", "UNKNOWN"))
PY
)
[ "$SECRETS" = "0" ]

git -C "$CORPUS" fetch -q origin main
git -C "$CORPUS" add -A
DELETED_TORUS=$(git -C "$CORPUS" diff --cached --name-status | grep -c '^D\s*torus-knot-analysis/' || true)
[ "$DELETED_TORUS" = "0" ]
CHANGED=$(git -C "$CORPUS" diff --cached --numstat | wc -l)
BRANCH=$(git -C "$CORPUS" rev-parse --abbrev-ref HEAD)
if [ "$CHANGED" -gt 0 ]; then
  git -C "$CORPUS" commit -q -s -m "corpus(sync-164): LPI-93/94/95, tropical valuation & second-wall Lean proofs, Palomar P670-P678, V0 PRs (seq 7808, --include-torus)"
fi
SHA=$(git -C "$CORPUS" rev-parse HEAD)
git -C "$CORPUS" merge-tree --write-tree origin/main HEAD >/dev/null

cat > "$RECEIPT" <<EOF
STATUS: READY_TO_PUSH
BRANCH: $BRANCH
COMMIT: $SHA
CHANGED_FILES: $CHANGED
DELETED_TORUS: $DELETED_TORUS
VERIFY_3X_I: PASS (-I -B, -I -O -B, -I -B -W error)
SHA256SUMS: PASS ($SHA_LINES files)
LIVE_SECRETS_REMAINING: $SECRETS
MERGE_TREE_VS_MAIN: PASS (RC=0)
EOF
cat "$RECEIPT"
