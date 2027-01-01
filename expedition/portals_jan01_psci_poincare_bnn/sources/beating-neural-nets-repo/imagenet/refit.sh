#!/usr/bin/env bash
# Run from a writable directory with space for the packed data and feature caches.
set -euo pipefail
if [[ $# -ne 3 || ( $1 != 6.2 && $1 != 6.3 ) ]]; then
    echo 'Usage: bash imagenet/refit.sh 6.3 train work63' >&2
    exit 2
fi
release=$(cd "$(dirname "$0")" && pwd)
version=$1
dest=$3
mkdir "$dest"
cp -R "$release/$version/training/." "$dest/"
python -B "$release/prepare.py" "$version" "$2" "$dest/data"
cd "$dest"
export CUDA_VISIBLE_DEVICES=${CUDA_VISIBLE_DEVICES:-0,1}
if [[ $version == 6.3 ]]; then
    mv observation0.json expected0.json
    mv observation1.json expected1.json
    python -B - <<'PY'
from bank_u import both, observe, order, audit
both(observe, "observation", order, "", 16)
audit("observation")
PY
    cmp expected0.json observation0.json
    cmp expected1.json observation1.json
fi
bash refit.sh
