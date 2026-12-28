#!/bin/bash
set -euo pipefail
file=v4_turbo_chunk_lut4_and_depth_eq
tar --sort=name --mtime='UTC 2026-12-28' --owner=0 --group=0 --numeric-owner --transform="s,^deliverable,experiments/$file," -cf - deliverable |gzip -n > "$file.tar.gz"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
tar -C "$tmp" -xf "$file.tar.gz"
"$tmp/experiments/$file/reproduce_cpu.sh" > archive-summary.txt
cmp archive-summary.txt deliverable/results/summary.json
sha256sum "$file.tar.gz"
