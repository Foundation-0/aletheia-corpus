#!/usr/bin/env bash
set -euo pipefail
REPO="[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus"
OUT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/corpus_history_audit.log"
PAT='(ghp_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|hf_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|AIzaSy[0-9A-Za-z_-]{30,}|sk-(proj-|live-|ant-)?[A-Za-z0-9_-]{24,}|-----BEGIN (RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----)'
{
  echo "=== COMMITS ==="
  git -C "$REPO" log --all --oneline -n 20
  echo "=== SENSITIVE PATHS ==="
  for c in $(git -C "$REPO" rev-list --all); do
    git -C "$REPO" ls-tree -r --name-only "$c" | grep -E '(^|/)(\.env|chabi/|id_rsa|id_ed25519|HOLD_PRIVATE_TOS|.*\.pem$)' | sed "s|^|$c:|" || true
  done | sort -u | head -n 40
  echo "=== LIVE SECRET GREP ==="
  for c in $(git -C "$REPO" rev-list --all); do
    echo "--- commit $c ---"
    git -C "$REPO" grep -I -n -E "$PAT" "$c" -- ':!tools/compile_aletheia_corpus.py' ':!SECRET_SCRUB_RECEIPT.json' 2>/dev/null | cut -c1-140 | head -n 30 || true
  done
  echo "=== DONE ==="
} > "$OUT" 2>&1
head -n 40 "$OUT"
