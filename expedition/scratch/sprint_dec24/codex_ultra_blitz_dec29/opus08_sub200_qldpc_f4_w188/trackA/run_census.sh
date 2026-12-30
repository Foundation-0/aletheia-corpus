#!/usr/bin/env bash
# exhaustive weight-6 (3+3) 2BGA census over all GAP non-abelian groups of order 36..100
cd "$(dirname "$0")"
mkdir -p census
python3 -I -c "
import json
idx=json.load(open('gapgroups/index.json'))
idx.sort(key=lambda g:(g['gap_id'][0], g['gap_id'][1]))
for g in idx: print(g['file'][:-4])
" > census/group_list.txt
cat census/group_list.txt | xargs -P "${1:-8}" -I{} sh -c 'if [ ! -s census/{}.done ]; then ./qdist bga gapgroups/{}.tbl 4 24 400000000 census/{}.jsonl 3 3 8 3000000 2> census/{}.err && echo ok > census/{}.done; fi'
echo CENSUS_DONE
