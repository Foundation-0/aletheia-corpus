#!/bin/bash
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
src="$HOME/.cache/aletheia-snaps/qec_higher_distance_blinded_r1"
dst="${1:-patched}"
test ! -e "$dst"
cp -R "$src" "$dst"
chmod -R u+rwX "$dst"
patch --batch -p1 -d "$dst" < candidate_hardening.patch
(cd "$dst"; python3 -I -B -W error refresh_release.py; sha256sum -c SHA256SUMS)
