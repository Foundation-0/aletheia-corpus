"""Recompute released tables and verdicts in a CPU-only process."""
import ast
from collections import defaultdict
import csv
from decimal import Decimal as D
import io
import json
from pathlib import Path
import sys
from statistics import median

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from auditlib import check,match,pin,read,packed,inputs,seal
from design import REF,SEEDS,split,sha
import service_audit as perf
import quality_audit as quality
from long_audit import reduce_long

def encode(obj):
    return (json.dumps(obj,sort_keys=True,indent=2,allow_nan=False,default=str)+'\n').encode()

def csv_bytes(rows):
    buf=io.StringIO()
    fields=list(dict.fromkeys(k for r in rows for k in r))
    writer=csv.DictWriter(buf,fieldnames=fields,lineterminator='\n',restval=0)
    writer.writeheader()
    writer.writerows(rows)
    return buf.getvalue().encode()

def worker(label,tables):
    base='raw/'+label
    r=read(base+'.run.json')
    mem=int(Path(base+'.mem_kib').read_text())
    pre,free=map(int,Path(base+'.pre_mib').read_text().split(','))
    end,rc,post=map(int,Path(base+'.post_mib').read_text().split())
    check(mem>=10485760 and 0<=pre<50 and free>7400 and r['lock']=='heavy_model_loader.lock','resource preflight')
    check(r['state']=='ok' and rc==0 and r['cleanup_bytes']==0 and 0<=post<50 and
          0<r['start']<r['end']<=end and 'RTX 3080' in r['device'],'teardown')
    deps=['models.py','kernel_scan.py','guard.sh','worker.py','prose.py']
    kind=label.split('_')[0]
    deps+=[kind+'.py']
    if kind in ('serving','streaming','profileops'):
        deps+=['nl5.cu','fused.py','online.py','precision.py','decode.py']
    if kind!='fresh':
        deps+=['inference.py','router.py','memory.py','design.py']
    if kind=='fresh':
        deps+=['training.py']
    for f in deps:
        check(any(p.exists() and pin(p)==r['sources'][f] for p in [Path(f),Path('raw/history')/f]),'source '+label+' '+f)
    tables['WORKERS'].append(dict(worker=label,start=r['start'],end=r['end'],device=r['device'],
        torch=r['torch'],triton=r['triton'],host_kib=mem,pre_mib=pre,cleanup_bytes=r['cleanup_bytes'],post_mib=post))
    return r

def preflight(tables):
    seal(Path('PREREGISTRATION.json').read_bytes(),Path('PREREGISTRATION.sha256').read_bytes())
    plan=read('PREREGISTRATION.json')
    check(pin(REF/'SHA256SUMS')=='62978c64664acc6a1c552b4bac792e85aab7151ce4ba0e5e7e63fd19f9e9dee8','archive seal')
    archive={f:h for h,f in (line.split('  ',1) for line in (REF/'SHA256SUMS').read_text().splitlines())}
    for k in ['models','kernel_scan','memory','training','router','stimuli','prose','lengths','precision','evaluate','retrieval']:
        check(pin(k+'.py')==archive[k+'.py'],'unmodified '+k)
    for f in ['DECODE_POOLED.csv','PREDICTIONS.csv',*[f'raw/{k}{s}.json' for s in SEEDS for k in 'JD']]:
        check(pin(REF/f)==archive[f],'external '+f)
    for k in ('train','validation','test'):
        x=split(plan,k)
        tables['SPLITS'].append(dict(split=k,bytes=len(x),sha256=sha(x)))
    match(Path('CALIBRATION.md').read_bytes(),Path('raw/protocol.sha256').read_text().split()[0],'protocol')
    return plan

def supplemental(tables,plan,sources):
    stream=packed('streaming')
    check(len(stream)==18,'long stream count')
    for row in stream:
        check(row['positions']==6*(row['t']+7) and
              (row['copy']==row['action']==0)==(row['actual']==row['expected']),'long stream')
        tables['STREAMING'].append({**row,'arm':{'base':'nl5','cal':'lf','prose':'cal'}[row['arm']]})
    records=packed('precast')
    check(len(records)==12,'precast coverage')
    for a,b in zip(records[::2],records[1::2]):
        check(a['B']==b['B'] and a['seed']==b['seed'] and a['reuse']==0 and b['reuse']==1 and
              a['core']==b['core']==plan['cores']['C'+str(a['seed'])]['final'],'precast sources')
        tables['PRECAST'].append(dict(seed=a['seed'],B=a['B'],extra_bytes=b['bytes'],
              standard_ns=median(map(D,a['ns'])),reused_ns=median(map(D,b['ns'])),
              **{k:int(a[k]==b[k]) for k in ('hidden','logits','state')}))

def build():
    tables=defaultdict(list)
    plan=preflight(tables)
    labels=['experiment_base','experiment_a','experiment_c','calibration_fit','experiment_cal','retention_all',
            'profileops_pair','calibration_prose','experiment_prose','retention_prose',
            *[f'{kind}_{s}' for kind in ('fresh','serving') for s in SEEDS],'streaming_long','precast_check']
    jobs={k:worker(k,tables) for k in labels}
    ordered=sorted((r['start'],r['end']) for r in jobs.values())
    check(all(a[1]<b[0] for a,b in zip(ordered,ordered[1:])),'serialization')
    check(jobs['experiment_base']['end']<jobs['calibration_fit']['start']<jobs['calibration_fit']['end']
          <jobs['experiment_cal']['start'] and int(Path('raw/protocol.ns').read_text())<jobs['calibration_prose']['start'],
          'experiment order')
    for f in Path('.').rglob('*.py'):
        check(not any(isinstance(x,ast.Assert) for x in ast.walk(ast.parse(f.read_text()))),'bare assertion')
    sources={}
    for seed in SEEDS:
        w=perf.training(seed,tables)
        windows=inputs(w,read(REF/f'raw/J{seed}.json'),plan,split(plan,'test'))
        sources[seed]=quality.provenance(plan,seed,tables)
        quality.wiki(seed,windows,tables)
    heads=('nl5','cal','lf')
    service=quality.archive(plan,tables,sources)
    decisions=quality.decisions(tables,heads)
    check((decisions['nl5/4096']['hit'],decisions['nl5/4096']['off'],decisions['nl5/2048']['hit'])==
          (7573,12654,7581),'reference replay')
    long_pin=reduce_long(plan,tables,expected=sources)
    perf.profile(tables)
    for seed in SEEDS:
        perf.serving(plan,seed,tables,service[seed],sources[seed])
    serves=perf.pool(tables)
    supplemental(tables,plan,sources)
    verdicts={}
    for m,arm in zip(heads,('fused','cal','lf')):
        g=decisions[m+'/4096']
        short=decisions[m+'/2048']
        s=serves[arm]
        exact=not any(s['mismatch'].values())
        verdicts[m]=dict(G1=all(r['win'] and r['identical'] for r in tables['TRAIN_CHECK']),
             G2=g['cells']==10,G2_short=short['cells']==10,G3=all(r['G3'] for r in tables['WIKI'] if r['arm']==m),
             G4=exact and sum(s['wins'][1:])==12,G4_Fused=exact and sum(s['wins'])==15,
             G5=all(g['controls'].values()),G5_short=all(short['controls'].values()))
    result=dict(verdicts=verdicts,quality=decisions,serving=serves,long_sha256=long_pin,
                archive_sha256=plan['nl']['corpus_sha256'])
    files={k+'.csv':csv_bytes(rows) for k,rows in tables.items()}
    files['DECISIONS.json']=encode(result)
    return files,result

if __name__=='__main__':
    files,result=build()
    for name,data in files.items():
        Path(name).write_bytes(data)
    print(result['verdicts'])
