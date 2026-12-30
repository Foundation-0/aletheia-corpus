#!/usr/bin/env bash
# exhaustive weight-6 (|a|=|b|=3) 2BGA search over all groups in groups/index.json
cd "$(dirname "$0")"
python3 -I -c "
import json
idx=json.load(open('groups/index.json'))
idx.sort(key=lambda g:g['order'])
for g in idx: print(g['file'][:-4])
" > runs/group_list.txt
cat runs/group_list.txt | xargs -P 7 -I{} sh -c 'if [ ! -s runs/w33_{}.jsonl.done ]; then ./qdist bga groups/{}.tbl 4 24 50000000 runs/w33_{}.jsonl 3 3 2> runs/w33_{}.err && echo ok > runs/w33_{}.jsonl.done; fi'
echo SEARCH_DONE
