#!/bin/bash
set -eu
export CUDA_VISIBLE_DEVICES=""
tag=$1
out="audit/$tag"
mkdir -p "$out"
orig=$(cat audit/pin.txt)
git -C official fetch --no-tags https://github.com/unitaryfoundation/qldpc-challenge.git main
top=$(git -C official rev-parse FETCH_HEAD)
echo "$top" > "$out/head.txt"
git -C official log --format='%H %cs %s' "$orig..$top" > "$out/changes.txt"
git -C official diff --name-status --no-renames "$orig" "$top" > "$out/diff.tsv"
python audit/read_open.py "$tag"
python audit/board.py "$tag"
python - "$tag" <<'PY'
import sys,csv,subprocess
from pathlib import Path
sys.path.insert(0,'audit')
from board import row,save
folder=Path('audit')/sys.argv[1]
top=(folder/'head.txt').read_text().strip()
mapping={a[1]:a for a in list(csv.reader(open('audit/board.csv')))[1:]}
for line in (folder/'diff.tsv').read_text().splitlines():
    status,p=line.split('\t')
    if not p.startswith('codes/') or not p.endswith('.json'):continue
    slug=Path(p).stem
    if status=='D':
        del mapping[slug]
    else:
        dest=folder/p
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes(subprocess.check_output(['git','-C','official','show',f'{top}:{p}']))
        mapping[slug]=row(dest,top[:12])
save(mapping.values(),folder/'board.csv')
PY
