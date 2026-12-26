import sys,os,json,subprocess,hashlib
from pathlib import Path
from datetime import datetime
from fractions import Fraction
assert os.environ.get('CUDA_VISIBLE_DEVICES')==''
ids=sys.argv[1:] or ['6b2d22dab24e6835cb641bfd']
def save(name,data):
    Path(name+'.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
jobs=[]
for jid in ids:
    info=json.loads(subprocess.check_output(['hf','jobs','inspect',jid,'--format','json']))[0]
    print(info['status'],info['durations'])
    assert info['flavor']=='l4x1' and info['retry']==0
    meta={k:info.get(k) for k in ('id','name','started_at','finished_at','created_at','status','durations','flavor','url','docker_image','retry')}
    meta['stages']=info['command'][3:]
    if meta['finished_at'] and meta['started_at']:
        elapsed=datetime.fromisoformat(meta['finished_at'])-datetime.fromisoformat(meta['started_at'])
        ms=elapsed//__import__('datetime').timedelta(milliseconds=1)
        meta.update(running_ms=ms,runtime_cost_fraction_USD=str(Fraction(ms,4500000)),
                    runtime_cost_USD=ms/4500000,rounded_up_minutes=(ms+59999)//60000)
    rows=[]
    for line in subprocess.check_output(['hf','jobs','logs',jid],text=True).splitlines():
        if line.startswith('S3 '): rows.append(json.loads(line[3:]))
        elif line: print(line[:250])
    print('parsed',len(rows))
    for row in rows:
        if row['kind']=='error': print(row)
    save('parsed_'+jid,rows)
    jobs.append(meta)
save('jobs',dict(jobs=jobs,rate_USD_h=0.80,invoice_USD=None,timeout='45m',
     note='Exact pro rata arithmetic on HF started_at through finished_at. HF inspect omits billed amount and start-phase billing. Rounded minute alternative supplied.',
     billing='https://huggingface.co/docs/hub/jobs-pricing'))
