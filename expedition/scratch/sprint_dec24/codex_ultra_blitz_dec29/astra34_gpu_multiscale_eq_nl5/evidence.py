"""Portable provenance, arrays and integer power integration. No numerical libraries."""
import ast
import bisect
import csv
from decimal import Decimal as D, getcontext
import gzip
import hashlib
import json
import math
from pathlib import Path
import random
import struct
import zipfile
from types import SimpleNamespace
import prose

getcontext().prec=48
SEAL="da93c2b178b1f6d1c84cb11eeba01104178ddc02671b2a3ee773fde07aefdc69"
SEEDS=[24017,24043,24089]
BATCHES=[1,8,32,64,128]
MODES=["nl5","nl4","window","matched","isolated","combined","bare","local"]
DEPLOY='C+G-NL5'
ARMS=['A','C',DEPLOY]
TRAIN=['A','C','C-selckpt']
LENGTHS=[(4096,4000),(8192,8000),(2048,1952)]
HOME=b'/'+b'home'+b'/'
MIB=2**20


class Invalid(ValueError):
    pass


def check(ok,reason):
    if not ok:
        raise Invalid(reason)


class DiscreteRandom(random.Random):
    """Replay the generator's uniform choices from the exact underlying 53 random bits."""
    def choices(self,population,*,k):
        out=[]
        for _ in range(k):
            word=((self.getrandbits(32)>>5)<<26)+(self.getrandbits(32)>>6)
            out.append(population[(word*len(population))>>53])
        return out

    def random(self):
        raise Invalid('binary real draw in audit')

    def _randbelow(self,n):
        # Explicit integer sampling also prevents fallback to random() in inherited helpers.
        count=n.bit_length()
        while True:
            value=self.getrandbits(count)
            if value<n:
                return value


# Only the replay process substitutes the integer sampler. Both input digests
# must match the untouched generator used at preflight and during measurement.
prose.random=SimpleNamespace(Random=DiscreteRandom)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def match(data,digest,why):
    check(sha(data)==digest,why)


def pin(path):
    return sha(Path(path).read_bytes())


def invalid_constant(s):
    raise Invalid(s)


def read(path):
    return json.loads(Path(path).read_bytes(),parse_float=D,parse_constant=invalid_constant)


def seal(plan,receipt):
    match(plan,SEAL,'plan pin')
    check(receipt==(SEAL+'  PREREGISTRATION.json\n').encode(),'seal')


def plan_and_text():
    seal(Path('PREREGISTRATION.json').read_bytes(),Path('PREREGISTRATION.sha256').read_bytes())
    p=read('PREREGISTRATION.json')
    for k,v in p['inherited'].items():
        check(pin(k)==v,'inherited '+k)
    check(pin('prose.py')==p['data_program_sha256'],'generator')
    check(p['nl']['vocabulary']==[prose.TRAIN,prose.TEST] and p['nl']['reverse']==prose.REVERSED and
          p['nl']['writes']==prose.WRITES and p['nl']['questions']==prose.QUESTIONS and
          p['nl']['suites']==prose.SUITES and p['seeds']==SEEDS and p['batches']==BATCHES and
          p['router']['modes']==MODES and list(map(tuple,p['distances']))==LENGTHS,'split')
    check(len({s.lower() for s in prose.TRAIN+prose.TEST})==96,'split names')
    check(p['router']['counts']=={k:sum(math.prod(x) for x in shapes(k).values()) for k in MODES},'router formula')
    for split in ['train','validation','test']:
        raw=gzip.decompress(Path(split+'.utf8.gz').read_bytes())
        match(raw,p['expected_corpus']['corpus'][split],split+' bytes')
        if split=='train':
            prose.check_train(raw)
    zero_float={'compare','evidence','verify_astra34_gpu','mutate_astra34_gpu','forensics','lengths','devset','replay','tables','prose','memory','plot','report','reduction','run_r4','finalize'}
    for f in Path('.').glob('*.py'):
        if f.stem in zero_float:
            for node in ast.walk(ast.parse(f.read_bytes())):
                check(not (isinstance(node,ast.Constant) and type(node.value) is float),'binary literal')
                check(not (isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.func.id=='float'),'float cast')
        check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(f.read_bytes()))),'bare assertion')
    return p,raw


def inputs(w,j,p,raw):
    seed=w['seed']
    c=p['expected_corpus']
    check(w['corpus']==c['corpus'] and w['data']==c['windows'][f'8192/{seed}'],'windows')
    rng=random.Random(1000*seed+8192)
    for split,n in [('train',128),('validation',32),('test',64)]:
        starts=[rng.randrange(c['sizes'][split]-8192) for _ in range(n)]
        match(struct.pack(f'<{n}q',*starts),w['offsets'][split],'offsets')
    windows=[raw[i:i+8193] for i in starts]
    match(b''.join(windows),w['data']['test'],'test windows')
    train=[s for s,_ in prose.training_rows(seed)]
    match(b''.join(s.encode().ljust(256) for s in train),j['corpus'],'router inputs')
    check(j['clauses']==4*len(train)==16384 and j['gradients']==0 and
          j['frozen_after']==p['cores']['C'+str(seed)]['final'],'freeze')
    check(0<j['cache_peak']<6656*MIB,'fit activation peak')
    return windows


def shapes(mode):
    check(mode in MODES,'unknown router')
    shapes={'W_mem.weight':(24,256)}
    if mode not in ('nl4','window'):
        return {**shapes,'local.weight':(40,120),'local.bias':(40,),
             'refine.weight':(40,200),'refine.bias':(40,),'pointer.weight':(6,40),'pointer.bias':(6,),
             'event.0.weight':(32,9),'event.0.bias':(32,),'event.2.weight':(3,32),'event.2.bias':(3,)}
    if mode=='window':
        shapes.update({'norm.weight':(24,), 'norm.bias':(24,)})
    shapes.update({'pointer.0.weight':(128,72 if mode=='window' else 120),'pointer.0.bias':(128,),
                   'pointer.2.weight':(6,128),'pointer.2.bias':(6,)})
    shapes.update({'event.0.weight':(32,9),'event.0.bias':(32,),'event.2.weight':(3,32),'event.2.bias':(3,)})
    return shapes


def checkpoint(path,file_sha,expected):
    check(pin(path)==file_sha,'checkpoint sha')
    hs={k:hashlib.sha256() for k in expected}
    counts=dict.fromkeys(hs,0)
    inventory={k:{} for k in expected}
    with zipfile.ZipFile(path) as f:
        check(len(set(f.namelist()))==len(f.namelist()),'duplicate arrays')
        for name in f.namelist():
            key=name.partition('/')[0] if '/' in name else 'core'
            b=f.read(name)
            check(b[:8]==b'\x93NUMPY\x01\x00' and key in hs,'array')
            offset=10+int.from_bytes(b[8:10],'little')
            header=ast.literal_eval(b[10:offset].decode().strip())
            n=math.prod(header['shape'])
            inventory[key][name.partition('/')[-1].removesuffix('.npy')]=header['shape']
            check(header['descr']=='<f4' and not header['fortran_order'] and len(b)-offset==4*n,'float32')
            hs[key].update(b[offset:])
            counts[key]+=n
    for key,info in expected.items():
        if key!='core':
            check(inventory[key]==shapes(key),'head shape')
        check(hs[key].hexdigest()==info['final'] and counts[key]==info['params'],'parameter digest')


def provenance(source,p,j,arm,modes):
    core=p['cores'][arm+str(j['seed'])]['final']
    check(source==dict(core=core,heads={m:j['heads'][m]['final'] for m in modes}),'weight reuse')


def training(r,steps,params):
    check(r['params']==params and len(r['losses'])==steps,'budget')
    check(all(type(x) is D and x.is_finite() and x>0 for x in r['losses']),'finite loss')
    check(6656*MIB>r['peak']>=params*4 and len(bytes.fromhex(r['final']))==32,'training receipt')


def loss_delta(a,b):
    check(len(a['losses'])==len(b['losses'])==128,'paired updates')
    return max(abs(x-y) for x,y in zip(a['losses'],b['losses']))


def paired(w,j,p):
    seed=w['seed']
    check(list(w['arms'])==p['train_order'][str(seed)]==random.Random(seed).sample(TRAIN,3),'arm order')
    check(len({r['initial'] for r in w['arms'].values()})==1,'init')
    for r in w['arms'].values():
        training(r,128,2240256)
    for arm in 'AC':
        info=p['cores'][arm+str(seed)]
        checkpoint(f'../astra32_gpu_eq_window_nl4/weights/{arm}{seed}.npz',info['file'],{'core':info})
    provenance(j['source'],p,j,'C',[])
    heads=j['heads']
    checkpoint(f'weights/router{seed}.npz',j['file'],heads)
    check(list(heads)==MODES and len({v['tokens'] for v in heads.values()})==1,'paired draws')
    reference=p['training_pins'][str(seed)]
    check(j['corpus']==reference['corpus'] and heads['window']['draws']==reference['draws'],'archived fit inputs')
    for k,r in heads.items():
        training(r,1024,p['router']['counts'][k])
        check(len(bytes.fromhex(r['draws']))==32 and r['draws']==heads['nl4']['draws'],'same draws')
        check(r['wd_q']==D('0.01') and 0<r['tokens'] and
              r['params']<=(24000 if k=="nl5" else 25000) and r['params']*10000<115*2240256,'head')
    a,b=[w['arms'][k] for k in TRAIN[1:]]
    dev=next(r for r in read('diag/dev.json')['runs'] if r['seed']==seed)
    check(heads['nl5']['final']==dev['info'][p['router']['family']]['final'],'selected head refit')
    check(heads['nl4']['final']==reference['nl4']==dev['info']['nl4']['final'],'nl4 refit')
    return dict(seed=seed,nl4_reproduced=1,selected_reproduced=1,window_reproduced=int(heads['window']['final']==reference['window']),max_abs_loss=loss_delta(a,b),
                final_identical=int(a['final']==b['final']),C=a['final'],selective=b['final'])


def integrate(points):
    return sum((v[0]-u[0])*(u[1]+v[1]) for u,v in zip(points,points[1:]))


def stats(ns,area,tokens):
    check(all(type(x) is int and x>0 for x in [ns,area,tokens]),'integer energy inputs')
    sec=D(ns)/10**9
    joules=D(area)/(2*10**12)
    return dict(tokens=tokens,ns=ns,twice_mw_ns=area,seconds=sec,joules=joules,
                nvml_avg_power_w=joules/sec,energy_j_per_tok=joules/tokens,
                energy_tok_per_j=tokens/joules,energy_wh_run=joules/3600,tok_s=tokens/sec)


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
    check(not serving or ns>=10**9,'replay duration')
    calc=stats(ns,area,n*len(spans))
    check(samples==m['samples'],'poll count')
    for k,v in calc.items():
        if k not in ('tok_s','ns','twice_mw_ns','tokens'):
            check(abs(m[k]-v)<=v*D('1e-13'),'telemetry '+k)
    return dict(samples=samples,**calc)


def spans(name,r):
    kind=name[0]
    if kind=='W':
        return {arm:(1,8192,128*8192,'bytes') for arm in TRAIN}
    if kind=='J':
        return {'cache':(32,256,4096*256,'padded bytes'),
                **{k:(128,'variable',x['tokens'],'word tags') for k,x in r['heads'].items()}}
    if kind=='N':
        return {f'{t}/{s}':(16,t,256*t,'unique prompt bytes') for t,d in LENGTHS for s in prose.SUITES}
    if kind=='E':
        return {**{k+'/wiki':(1,8192,64*8192,'bytes') for k in 'AC'},
                **{k+'/phase':(256,4096,256*r['arms'][k]['phase']['generated'],'generated bytes') for k in 'AC'}}
    return {'online':(16,224,16*160,'online steps per sequence summed'),
            **{f"{a['arm']}/{a['batch']}":(a['batch'],8192,32*a['batch'],'generated bytes')
               for a in r['cells'] if 'oom' not in a}}


def worker(name,tables):
    path=Path('raw',name+'.json')
    seed=int(name[1:])
    result=read(path)
    check(result['seed']==seed,'seed')
    attempts=sorted(Path('raw').glob(name+'.*.run.json'))
    success=[read(f) for f in attempts if read(f)['state']=='ok']
    check(len(success)==1,'unique successful worker')
    meta=success[0]
    tag=meta['tag']
    mem_kib=int(Path(tag+'.mem_kib').read_text())
    check(mem_kib>=10*1024*1024,'host memory')
    pre,free=map(int,Path(tag+'.pre_mib').read_text().split(','))
    end,rc,mib=map(int,Path(tag+'.post_mib').read_text().split())
    check(0<=pre<50 and free>7400 and 0<=mib<50 and rc==0 and meta['cleanup_bytes']==0,'cleanup')
    check(meta['plan']==SEAL and meta['sealed']<meta['started']<meta['ended']<=end,'chronology')
    check(meta['guarded'] and meta['sm']==[8,6] and read('PREREGISTRATION.json')['device']=='one '+meta['device']+', 8 GiB'
          and 7680*MIB<=meta['device_bytes']<=8295*MIB,'device')
    check(meta['tag'].startswith('raw/'+name+'.') and meta['started']>0,'worker tag')
    check(meta['nvml_binding']=='e5adb2fc5764d8c0b4d622ff6ac202c86a45a14be41fcaa9ce442fa62e4e7ad6','binding')
    modules=dict(W=['training'],J=['joint'],N=["retrieval","lengths"],E=['evaluate'],D=["decode","online","precision"])
    required={'guard.sh','run_benchmark.py','models.py','kernel_scan.py','stimuli.py','prose.py'}
    if name[0]!='W':
        required.update(['inference.py','router.py','memory.py'])
    required.update(f+'.py' for f in modules[name[0]])
    check(set(meta['source'])==required,'source inventory')
    for f,h in meta['source'].items():
        match(Path(f).read_bytes(),h,'worker source '+f)
    check(pin(path)==meta['result'] and pin(tag+'.power.json')==meta['power'],'raw digest')
    power=read(tag+'.power.json')
    trace=power['trace']
    times=[x[0] for x in trace]
    check(all(a<b for a,b in zip(times,times[1:])) and all(p>0 and b>0 for _,p,b in trace),'power samples')
    check(meta['peak_sample']==max(row[2] for row in trace) and
          max(meta['peak_sample'],meta['peak_since_reset'])<6656*MIB,'device memory')
    check(pin(tag+'.csv')==meta['spans_csv'],'worker CSV digest')
    with open(tag+'.csv',newline='') as f:
        csv_rows=list(csv.reader(f))
    expected_csv=[['span','tokens','samples','intervals','ns']]
    ms=power['meters']
    budget=spans(name,result)
    check(set(budget)==set(ms),'meter coverage')
    intervals=sorted((a[0],b[0]) for m in ms.values() for a,b in m['intervals'])
    check(all(a[1]<=b[0] for a,b in zip(intervals,intervals[1:])),'timing overlap')
    check(all(0<v[2]<6656*MIB for m in ms.values() for pair in m['intervals'] for v in pair),'endpoint memory')
    if name.startswith('W'):
        check(list(ms)==list(result['arms']),'actual timed order')
    metrics={}
    for k,m in ms.items():
        b,t,n,unit=budget[k]
        metrics[k]=meter(m,trace,times,n,name[0]=='D' and k!='online')
        expected_csv.append([k,str(m['tokens']),str(m['samples']),str(len(m['intervals'])),str(metrics[k]['ns'])])
        tables['TELEMETRY'].append(dict(worker=name,span=k,B=b,T=t,unit=unit,**metrics[k]))
    check(csv_rows==expected_csv,'worker spans')
    ns=times[-1]-times[0]
    area=integrate(trace)
    j=D(area)/(2*10**12)
    tables['WORKERS'].append(dict(name=name,started=meta['started'],ended=meta['ended'],device=meta['device'],
                mem_kib=mem_kib,pre_mib=pre,free_mib=free,allocated=meta['cleanup_bytes'],post_mib=mib,
                attempts=len(list(Path('raw').glob(name+'.*.log'))),
                samples=len(times),seconds=D(ns)/10**9,mean_poll_ms=D(ns)/10**6/(len(times)-1),
                peak_board_mib=D(max(x[2] for x in trace))/MIB,nvml_avg_power_w=j*10**9/ns,
                energy_wh_run=j/3600,active_wh=sum(v['energy_wh_run'] for v in metrics.values())))
    return result,metrics
