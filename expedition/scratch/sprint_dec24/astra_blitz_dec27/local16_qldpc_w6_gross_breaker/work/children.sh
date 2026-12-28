set -euo pipefail
cd deliverable
sha256sum oracle_?.py data/codes/*.json >../work/full.sha
run_cut(){
 local side=$1 mode=$2
 shift 2
 while [ "$(wc -l < ../work/$side.$mode)" -lt 43 ];do
    if test -s "../work/$side.$mode.err";then exit 1;fi
    sleep 5
 done
 nice -n 14 python3 "$@" "oracle_$side.py" data/codes/{270-72-11,302-80-11,310-82-11,334-88-13,342-90-13}.json >"../work/$side.cut.$mode" 2>"../work/$side.cut.$mode.err"
}
for s in a b;do
 run_cut "$s" 1 -I -B &
 run_cut "$s" 2 -I -O -B &
 run_cut "$s" 3 -I -B -W error &
done
wait
sha256sum -c --quiet ../work/full.sha
sha256sum -c --quiet ../work/inputs.sha
for s in a b; do
 for t in 1 2 3;do
   python3 -I -B - "$s" "$t" <<'PY'
import json,sys
from pathlib import Path
s,t=sys.argv[1:]
lines=[]
for z in ['', 'cut.']:
 lines.extend(Path('../work/'+s+'.'+z+t).read_text().splitlines(keepends=True))
def get_key(line):
 x=json.loads(line)
 return str(x['n'])+'-'+str(x['k'])+'-'+str(x['X'].get('distance',x['X'].get('d')))
if {get_key(r) for r in lines}!={p.stem for p in Path('data/codes').glob('*.json')} or len(lines)!=48:
 raise ValueError('code set')
Path('../work/'+s+'.all.'+t).write_text(''.join(sorted(lines,key=get_key)))
PY
 done
 cmp ../work/$s.all.1 ../work/$s.all.2
 cmp ../work/$s.all.1 ../work/$s.all.3
 sha256sum ../work/$s.all.[123]
 cp ../work/$s.all.1 results/oracle_$s.jsonl
done
