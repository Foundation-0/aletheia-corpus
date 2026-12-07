#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES=""
export PYTHONDONTWRITEBYTECODE=1
export GIT_CONFIG_NOSYSTEM=1
unset GIT_DIR GIT_WORK_TREE || true

CACHE="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_6k_stage3/_repo_cache"
mkdir -p "$CACHE"

clone_public() {
  local repo="$1"
  local dest="$2"
  local priv
  priv=$(gh api "repos/$repo" --jq ".private")
  if [ "$priv" != "false" ]; then
    echo "REFUSING non-public repo: $repo (private=$priv)" >&2
    exit 1
  fi
  if [ ! -d "$dest/.git" ]; then
    git clone --depth 1 "https://github.com/$repo.git" "$dest" >/dev/null 2>&1
    echo "CLONED $repo -> $dest"
  else
    echo "EXISTS $repo -> $dest"
  fi
}

# 1. Public Foundation-0 repos not freshly checked out locally
clone_public "Foundation-0/formal-claims-audit" "$CACHE/formal-claims-audit"
clone_public "Foundation-0/bayt-al-hikma" "$CACHE/bayt-al-hikma"
clone_public "Foundation-0/incentre-lattices" "$CACHE/incentre-lattices"
clone_public "Foundation-0/fractals" "$CACHE/fractals"
clone_public "Foundation-0/cave-expedition" "$CACHE/cave-expedition"
clone_public "Foundation-0/quotient-lp-bounds" "$CACHE/quotient-lp-bounds"
clone_public "Foundation-0/gravity" "$CACHE/gravity"
clone_public "Foundation-0/project-asma" "$CACHE/project-asma"
clone_public "Foundation-0/proven-commons" "$CACHE/proven-commons"
clone_public "Foundation-0/spectral-inertia" "$CACHE/spectral-inertia"
clone_public "Foundation-0/point-charges" "$CACHE/point-charges"
clone_public "Foundation-0/f0" "$CACHE/f0"
clone_public "Foundation-0/virtual-human" "$CACHE/virtual-human"

# 2. Fetch extra Lean PRs on bayt-al-hikma
git -C "$CACHE/bayt-al-hikma" fetch --depth 1 origin pull/23/head:refs/heads/pr23 >/dev/null 2>&1 || true
mkdir -p "$CACHE/bayt-al-hikma-pr23"
git -C "$CACHE/bayt-al-hikma" archive pr23 | tar -x -C "$CACHE/bayt-al-hikma-pr23" 2>/dev/null || true

# 3. Fetch open Pure-Init Lean PRs on Foundation-0/math0
clone_public "Foundation-0/math0" "$CACHE/math0-main"
for pr in 76 66 64 63 62 61 60 48 43 42; do
  if git -C "$CACHE/math0-main" fetch --depth 1 origin "pull/$pr/head:refs/heads/pr$pr" >/dev/null 2>&1; then
    mkdir -p "$CACHE/math0-pr$pr"
    git -C "$CACHE/math0-main" archive "pr$pr" | tar -x -C "$CACHE/math0-pr$pr"
    echo "ARCHIVED Foundation-0/math0 PR #$pr"
  fi
done

# 4. Fetch Foundation-0/continuum main + PRs 33..40 to be 100% up-to-date with ground0 manifest
clone_public "Foundation-0/continuum" "$CACHE/continuum-main"
for pr in 33 34 35 36 37 38 39 40; do
  if git -C "$CACHE/continuum-main" fetch --depth 1 origin "pull/$pr/head:refs/heads/pr$pr" >/dev/null 2>&1; then
    mkdir -p "$CACHE/continuum-pr$pr"
    git -C "$CACHE/continuum-main" archive "pr$pr" | tar -x -C "$CACHE/continuum-pr$pr"
    echo "ARCHIVED Foundation-0/continuum PR #$pr"
  fi
done

# 5. Fetch Foundation-0/ground0 latest manifest (public)
clone_public "Foundation-0/ground0" "$CACHE/ground0"

echo "ALL PUBLIC FETCHES COMPLETE"
