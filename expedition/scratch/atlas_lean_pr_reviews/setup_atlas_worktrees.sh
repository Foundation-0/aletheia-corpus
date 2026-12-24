#!/usr/bin/env bash
set -euo pipefail
REPO="$HOME/Projects/atlas-lean-work"
MIRROR="$HOME/.cache/atlas-lean-mirror"
OUT="$HOME/Projects/expedition/scratch/atlas_lean_pr_reviews"

echo "[0] Cleaning partial clone..."
rm -rf "$REPO" "$HOME/Projects/atlas-wt-59233" "$HOME/Projects/atlas-wt-59231" "$HOME/Projects/atlas-wt-59229"

echo "[1] Instant local hardlink clone from $MIRROR..."
git clone --local "$MIRROR" "$REPO"
cd "$REPO"
git remote set-url origin https://github.com/ahrazzle/atlas-lean.git
git remote add upstream https://github.com/facebookresearch/atlas-lean.git

echo "[2] Shallow fetch (--depth=10, no-tags) of upstream/main + our 3 PR branches..."
timeout 120 git fetch --no-tags --depth=10 upstream main
timeout 120 git fetch --no-tags --depth=10 origin \
  feat/fermat-catalan-beal-from-abc \
  feat/erdos-367-935-393-from-abc \
  feat/erdos-936-977-364-from-abc

echo "[3] Checkout upstream/main cleanly..."
git checkout -B main upstream/main

echo "[4] Creating 3 clean worktrees..."
for pair in \
  "59233:feat/fermat-catalan-beal-from-abc" \
  "59231:feat/erdos-367-935-393-from-abc" \
  "59229:feat/erdos-936-977-364-from-abc"; do
  num="${pair%%:*}"
  br="${pair#*:}"
  wt="$HOME/Projects/atlas-wt-$num"
  git worktree add -B "$br" "$wt" "origin/$br"
done

echo "[5] Recording repo metadata..."
ls -la .github/workflows/ > "$OUT/ci_files.txt" 2>&1 || true
cat lakefile.toml > "$OUT/lakefile_main.toml" 2>&1 || true
cat lean-toolchain > "$OUT/lean_toolchain_main.txt" 2>&1 || true
cat lake-manifest.json > "$OUT/lake_manifest_main.json" 2>&1 || true

echo "[6] Scanning upstream/main for Abc, powerfulPart, IsKFull, Graph/Place metadata..."
{
  echo "=== Abc files ==="
  find . -maxdepth 5 -iname "*abc*" -not -path "./.git/*" -not -path "./.lake/*" | sort
  echo "=== powerfulPart / IsKFull defs ==="
  rg -n "def powerfulPart|theorem powerfulPart_factorization|def IsKFull|structure IsKFull|abbrev IsKFull" MathlibExt WantedExt Domains Atlas library 2>/dev/null | head -n 40 || true
  echo "=== Abc declarations ==="
  rg -n "def .*Abc|def .*abc|theorem .*abc|theorem .*Abc" MathlibExt WantedExt Domains Atlas library 2>/dev/null | head -n 40 || true
  echo "=== Sample Graph:/Place: headers in MathlibExt/NumberTheory ==="
  rg -n "^(Graph:|Place:|Source:)" MathlibExt/NumberTheory library/MathlibExt/NumberTheory 2>/dev/null | head -n 60 || true
  echo "=== Planned pages matching abc / fermat / beal / erdos / powerful ==="
  rg -n -i "abc|fermat|beal|catalan|erdos|powerful|squareful" formalization.yaml mkdocs.yml blueprint/ docs/ Atlas/ 2>/dev/null | head -n 80 || true
} > "$OUT/MAIN_SCAN_DUMP.txt"

echo "[7] Worktree git status & file paths:"
for pair in \
  "59233:feat/fermat-catalan-beal-from-abc" \
  "59231:feat/erdos-367-935-393-from-abc" \
  "59229:feat/erdos-936-977-364-from-abc"; do
  num="${pair%%:*}"
  wt="$HOME/Projects/atlas-wt-$num"
  echo "--- PR #$num ($wt) ---"
  git -C "$wt" log --oneline -n 5
  find "$wt" -maxdepth 5 \( -iname "*FermatCatalan*" -o -iname "*ErdosPowerful*" \) -not -path "*/.git/*"
done > "$OUT/WT_DIFF_STATS.txt"

echo "[8] Checking Mathlib rev vs local prebuilt cache..."
rg -n "mathlib" lake-manifest.json "$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/lake-manifest.json" > "$OUT/mathlib_rev_compare.txt" 2>&1 || true

echo "DONE_SETUP_ATLAS"
