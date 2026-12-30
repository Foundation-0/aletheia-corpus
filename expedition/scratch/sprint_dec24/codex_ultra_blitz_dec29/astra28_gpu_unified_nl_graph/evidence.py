"""Standard-library validation of the sealed plan, checkpoints, workers and meters."""
import ast
import bisect
import gzip
import hashlib
import json
import math
from pathlib import Path
import random
import struct
import zipfile

import prose

SEAL='49cfa464526b313bda6ee5537727b4017474f271bedc4ff02ee9b56bebf3a4ec'
CORRECTION='4bd2f24c29a328f446c105514b3455dce9b9ba504d131d6583ef2788031dcf30'
SEEDS=[24017,24043,24089]
BATCHES=[1,8,16,32,64,128]
MODES=['both','bare','equilibrium']
DEPLOY='C+G-NL'
ARMS=['A','C',DEPLOY]
TRAIN=['A','C','C-selckpt']
LENGTHS=[(4096,4000),(8192,8000)]


class Invalid(ValueError):
    pass


def check(ok,reason):
    if not ok:
        raise Invalid(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pin(path):
    return sha(Path(path).read_bytes())


def read(path):
    return json.loads(Path(path).read_text())


def plan_and_text():
    check(pin('PREREGISTRATION.json')==SEAL and
          Path('PREREGISTRATION.sha256').read_text()==SEAL+'  PREREGISTRATION.json\n','seal')
    check(pin('CORRECTION.json')==CORRECTION and
          Path('CORRECTION.sha256').read_text()==CORRECTION+'  CORRECTION.json\n','correction seal')
    extra=read('CORRECTION.json')
    check(extra['original']==SEAL and extra['observed_before_fix']==[pin(f'raw/N{s}.json') for s in SEEDS],'originals')
    p=read('PREREGISTRATION.json')
    for k,v in p['inherited'].items():
        check(pin(k)==v,'inherited')
    check(pin('prose.py')==p['data_program_sha256'],'generator')
    check(p['nl']['vocabulary']==[prose.TRAIN,prose.TEST] and
          p['nl']['writes']==prose.WRITES and p['nl']['questions']==prose.QUESTIONS,'split')
    raw=gzip.decompress(Path('test.utf8.gz').read_bytes())
    check(sha(raw)==p['expected_corpus']['corpus']['test'],'test text')
    for f in Path('.').glob('*.py'):
        check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(f.read_bytes()))),'bare assertion')
    return p,raw


def inputs(w,j,p,raw):
    seed=w['seed']
    c=p['expected_corpus']
    check(w['corpus']==c['corpus'] and w['data']==c['windows'][f'8192/{seed}'],'windows')
    rng=random.Random(1000*seed+8192)
    for split,n in [('train',128),('validation',32),('test',64)]:
        starts=[rng.randrange(c['sizes'][split]-8192) for _ in range(n)]
        check(sha(struct.pack(f'<{n}q',*starts))==w['offsets'][split],'offsets')
    windows=[raw[i:i+8193] for i in starts]
    check(sha(b''.join(windows))==w['data']['test'],'test windows')
    rng=random.Random(seed+7000)
    episodes=[prose.short(rng) for _ in range(640*8)]
    lengths=[len(s)-1 for s in episodes]
    check(j['max_episode']==max(lengths)+1<=256 and j['valid_tokens']==640*8192+sum(lengths),'lengths')
    check(j['data']['nl']==sha(b''.join(s.encode().ljust(257) for s in episodes)) and
          j['data']['length']==sha(struct.pack('<5120q',*lengths)),'short corpus')
    return windows


def checkpoint(path,r):
    check(pin(path)==r['file'],'checkpoint sha')
    expected={'core':r,**r.get('routers',{})}
    hs={k:hashlib.sha256() for k in expected}
    counts=dict.fromkeys(hs,0)
    with zipfile.ZipFile(path) as f:
        check(len(set(f.namelist()))==len(f.namelist()),'duplicate arrays')
        for name in f.namelist():
            key=name.partition('/')[0] if '/' in name else 'core'
            b=f.read(name)
            check(b[:8]==b'\x93NUMPY\x01\x00' and key in hs,'array')
            offset=10+int.from_bytes(b[8:10],'little')
            header=ast.literal_eval(b[10:offset].decode().strip())
            n=math.prod(header['shape'])
            check(header['descr']=='<f4' and not header['fortran_order'] and len(b)-offset==4*n,'float32')
            hs[key].update(b[offset:])
            counts[key]+=n
    for key,info in expected.items():
        check(hs[key].hexdigest()==info['final'] and counts[key]==info['params'],'parameter digest')


def provenance(source,j,arm,modes):
    info=j['arms'][arm]
    check(source==dict(core=info['final'],heads={m:info['routers'][m]['final'] for m in modes}),'weight reuse')


def training(r,steps,params):
    check(r['params']==params and len(r['losses'])==steps,'budget')
    check(all(math.isfinite(x) and x>0 for x in r['losses']),'finite loss')
    check(r['peak']>=params*4 and len(bytes.fromhex(r['final']))==32,'training receipt')


def paired(w,j):
    initial=set()
    for record,steps,order in [(w,128,TRAIN),(j,640,list('ACR'))]:
        i=SEEDS.index(w['seed'])
        check(list(record['arms'])==order[i:]+order[:i],'arm order')
        for arm,r in record['arms'].items():
            initial.add(r['initial'])
            training(r,steps,2240256)
            if record is j:
                checkpoint(f"weights/{arm}{j['seed']}.npz",r)
    check(len(initial)==1,'init')
    heads=j['arms']['C']['routers']
    check(list(heads)==MODES,'modes')
    for k,r in heads.items():
        training(r,512,15976 if k=='both' else 11880)
        check(r['wd_q']==(.005 if k=='both' else .01) and 0<r['tokens']<=512*1024*7,'head')
    a,b=[w['arms'][k] for k in TRAIN[1:]]
    return dict(seed=w['seed'],max_abs_loss=max(abs(x-y) for x,y in zip(a['losses'],b['losses'])),
                final_identical=a['final']==b['final'],C=a['final'],selective=b['final'])


def integrate(points):
    return sum((v[0]-u[0])*(u[1]+v[1]) for u,v in zip(points,points[1:]))


def meter(m,trace,times,n,serving):
    spans=m['intervals']
    check(len(spans)>0 and (serving or len(spans)==1),'span count')
    check(m['tokens']==len(spans)*n,'token count')
    ns=area=samples=0
    prev=times[0]
    for a,b in spans:
        check(prev<=a[0]<b[0]<=times[-1] and min(a[1:]+b[1:])>0,'endpoints')
        prev=b[0]
        pts=[a]+trace[bisect.bisect_right(times,a[0]):bisect.bisect_left(times,b[0])]+[b]
        ns+=b[0]-a[0]
        area+=integrate(pts)
        samples+=len(pts)
    sec=ns*1e-9
    joules=area/2e12
    check(not serving or sec>=1,'replay duration')
    calc=dict(tokens=n*len(spans),samples=samples,seconds=sec,joules=joules,
              nvml_avg_power_w=joules/sec,energy_j_per_tok=joules/m['tokens'],
              energy_tok_per_j=m['tokens']/joules,energy_wh_run=joules/3600)
    for k,v in calc.items():
        check(v==m[k],'telemetry '+k)
    return calc


def worker(name):
    path=Path('raw',name+'.json')
    seed=int(name[1:])
    result=read(path)
    check(result['seed']==seed,'seed')
    attempts=sorted(Path('raw').glob(name+'.*.run.json'))
    success=[read(f) for f in attempts if read(f)['state']=='ok']
    check(len(success)==1,'unique successful worker')
    meta=success[0]
    if name[0]=='X':
        check(meta['correction']==CORRECTION and meta['correction_sealed']<meta['started'],'correction pin')
    tag=meta['tag']
    end,rc,mib=map(int,Path(tag+'.post_mib').read_text().split())
    check(0<=mib<50 and rc==0 and meta['cleanup_bytes']==0,'cleanup')
    check(meta['plan']==SEAL and meta['sealed']<meta['started']<meta['ended']<=end,'chronology')
    check(meta['guarded'] and meta['sm']==[8,6] and 'RTX 3080 Laptop' in meta['device']
          and 7.5*2**30<=meta['device_bytes']<=8.1*2**30,'device')
    check(meta['nvml_binding']=='e5adb2fc5764d8c0b4d622ff6ac202c86a45a14be41fcaa9ce442fa62e4e7ad6','binding')
    for f,h in meta['source'].items():
        check(pin(f)==h,'worker source '+f)
    check(pin(path)==meta['result'] and pin(tag+'.power.json')==meta['power'],'raw digest')
    power=read(tag+'.power.json')
    trace=power['trace']
    times=[x[0] for x in trace]
    check(all(a<b for a,b in zip(times,times[1:])) and all(p>0 and b>0 for _,p,b in trace),'NVML')
    ms=power['meters']
    budget={}
    if name[0]=='W':
        budget=dict.fromkeys(TRAIN,128*8192)
    if name[0]=='J':
        budget=dict.fromkeys('ACR',640*10240)
        budget.update({k:v['tokens'] for k,v in result['arms']['C']['routers'].items()})
    if name[0]=='D':
        budget={f"{r['arm']}/{r['batch']}":32*r['batch'] for r in result['cells'] if 'oom' not in r}
    check(set(budget)==set(ms),'meter coverage')
    metrics={k:meter(ms[k],trace,times,n,name[0]=='D') for k,n in budget.items()}
    sec=(times[-1]-times[0])*1e-9
    j=integrate(trace)/2e12
    record=dict(name=name,started=meta['started'],ended=meta['ended'],device=meta['device'],
                allocated=meta['cleanup_bytes'],post_mib=mib,attempts=len(list(Path('raw').glob(name+'.*.log'))),
                samples=len(times),seconds=sec,mean_poll_ms=1000*sec/(len(times)-1),
                peak_board_mib=max(x[2] for x in trace)/2**20,nvml_avg_power_w=j/sec,
                energy_wh_run=j/3600,active_wh=sum(v['energy_wh_run'] for v in metrics.values()))
    return result,metrics,record
