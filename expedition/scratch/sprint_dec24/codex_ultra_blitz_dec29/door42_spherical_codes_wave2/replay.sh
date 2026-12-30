#!/bin/bash
# Rebuild without changing any certified files. Python 3.12 or later.
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work"/{search,designs,higher,prior_art,codes}
cp build_codes.py "$work/"
cp -r search/out search/from179 "$work/search/"
cp -r designs/wins "$work/designs/"
cp -r higher/wins "$work/higher/"
cp prior_art/benchmarks.csv "$work/prior_art/"
ln -s "$PWD/prior_art/seeds" "$work/prior_art/seeds"
python3 -I -B -W error "$work/build_codes.py" > "$work/build.txt"
cmp comparisons.csv "$work/comparisons.csv"
cmp codes/SHA256SUMS "$work/codes/SHA256SUMS"
(cd "$work/codes" && sha256sum --check --quiet SHA256SUMS)
echo "Rebuilt $(wc -l < "$work/build.txt") JSONs and comparisons.csv byte-for-byte"
python3 -I -B -W error - "$work" <<'PY'
from zipfile import ZipFile
from pathlib import Path
import sys
name = 'review_integer_directions.zip'
with ZipFile(name) as a, ZipFile(Path(sys.argv[1])/name) as b:
    if a.namelist()!=b.namelist() or any(a.read(k)!=b.read(k) for k in a.namelist()):
        raise ValueError('archive comparison failed')
    print('All',len(a.namelist()),'integer direction exports identical')
PY
python3 -I -B -W error audit_release.py | cmp - receipts/release.txt
python3 -I -B -W error controls/screen.py | cmp - controls/results.csv
python3 -I -B -W error higher/controls.py | cmp - higher/controls.txt
echo "Release audit and both ancillary screens reproduced"
