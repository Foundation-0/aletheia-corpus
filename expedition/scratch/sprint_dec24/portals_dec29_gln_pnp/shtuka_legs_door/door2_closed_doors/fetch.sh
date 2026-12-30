#!/usr/bin/env bash
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
rev=9924a353b78b2920c20fdf585ae0e302d6206451
for file in "$@"; do
  dest=evidence/src/$file
  mkdir -p "$(dirname "$dest")"
  if [ ! -s "$dest" ]; then
    curl --max-filesize 300000 --max-time 18 -fsSL --retry 2 "https://raw.githubusercontent.com/constantterm/gln/$rev/$file" -o "$dest" || gh api "repos/constantterm/gln/contents/$file?ref=$rev" -H "Accept: application/vnd.github.raw+json" > "$dest"
  fi
  echo "$(git hash-object "$dest") $file"
done
