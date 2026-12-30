from pathlib import Path
import json,runpy
ns=runpy.run_path('bench/check.py')
records={}
for path in Path('results/bench').glob('*.json'):
    o=json.loads(path.read_bytes())
    code=o['code']
    c=json.loads(Path('results/codes/'+code+'.json').read_bytes())
    ticks=json.loads(Path('results/schedules/'+code+'.json').read_bytes())['ticks']
    records[code,o['cycles'],o['u']]=c,ticks,o
print('record field audit',len(records),sum(len(o['audit']) for c,t,o in records.values()))
ns['verify_csv'](records)
ns['verify_bitmaps'](records)
print('CSV, outcomes, paired replay checked.')
