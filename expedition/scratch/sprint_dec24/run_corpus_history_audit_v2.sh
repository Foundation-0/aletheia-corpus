#!/usr/bin/env bash
set -euo pipefail
REPO="[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus"
OUT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/corpus_history_audit_v2.log"
# Strict word-boundary live secret patterns (includes legacy 48-char sk- keys; zero 'task-' false matches)
PAT='(\bghp_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}|\bhf_[A-Za-z0-9]{20,}|\bAKIA[0-9A-Z]{16}\b|\bAIzaSy[0-9A-Za-z_-]{30,}|\bsk-(proj-|live-|ant-)[A-Za-z0-9_-]{24,}|\bsk-[A-Za-z0-9]{48}\b|\bxox[baprs]-[A-Za-z0-9-]{20,}|-----BEGIN (RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----)'
{
  echo "=== START $(date -u +%FT%TZ) ==="
  echo "=== REMOTE REFS ==="
  git -C "$REPO" for-each-ref --format='%(refname) %(objectname:short)' refs/remotes/origin
  echo "=== COMMIT COUNT (--remotes) ==="
  git -C "$REPO" rev-list --remotes --count
  echo "=== SENSITIVE PATHS (ALL --remotes COMMITS) ==="
  for c in $(git -C "$REPO" rev-list --remotes); do
    git -C "$REPO" ls-tree -r --name-only "$c" | grep -E '(^|/)(\.env|chabi/|id_rsa|id_ed25519|HOLD_PRIVATE_TOS|.*\.pem$)' | sed "s|^|$c:|" || true
  done | sort -u | head -n 60
  echo "=== LIVE SECRET GREP (ALL REMOTE BRANCH TIPS) ==="
  for ref in $(git -C "$REPO" for-each-ref --format='%(refname)' refs/remotes/origin); do
    echo "--- tip $ref ---"
    git -C "$REPO" grep -I -n -E "$PAT" "$ref" -- ':!tools/compile_aletheia_corpus.py' ':!SECRET_SCRUB_RECEIPT.json' 2>/dev/null | cut -c1-140 | head -n 30 || true
  done
  echo "=== LIVE SECRET DIFF PICKAXE (ALL --remotes HISTORY) ==="
  git -C "$REPO" -c diff.renameLimit=10000 log --remotes --no-renames -G "$PAT" --name-status --format="HIT %H %ad %s" --date=short -- ':!tools/compile_aletheia_corpus.py' ':!SECRET_SCRUB_RECEIPT.json' 2>/dev/null | head -n 80 || true
  echo "=== DONE $(date -u +%FT%TZ) ==="
} > "$OUT" 2>&1
tail -n 35 "$OUT"
