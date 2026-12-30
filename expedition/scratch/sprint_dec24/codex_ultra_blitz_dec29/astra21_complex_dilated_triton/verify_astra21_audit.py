"""Standalone, offline CPU verifier. No training, CUDA, or reducer imports."""
from pathlib import Path
import ast
import csv
import hashlib
import json
import math
import random
import re
import sys

import numpy as np
import pyarrow.parquet as parquet

HERE = Path(__file__).resolve().parent
PLAN_PIN = '14c686c898735a6bb237c601509031aae78b0710a1fa8edd18e2ecec23a51a85'
MANIFEST_PIN = '0ab6421be7ffdba4f4099d5bced97ccc8231596466b5b9cc54876952e442f311'
LENGTHS = (64,128,256,512,1024)
SEEDS = (21017,21043,21089)
DELAYS = (1,2,4,8,16,32)
BANKS = [(1,2),(4,8),(16,32),(1,1)]
ARMS = ('CausalAttn-SDPA','RealDilated-1Step','ComplexSpinor-1Step','Hybrid-Spinor+LocalAttn')


class Invalid(RuntimeError):
    pass


def check(condition,message):
    if not condition:
        raise Invalid(message)


def fingerprint(data):
    return hashlib.sha256(data).hexdigest()


def pin(data,expected):
    check(fingerprint(data)==expected,'SHA-256 mismatch')


def raw(path):
    return (HERE/path).read_bytes()


def unique(pairs):
    obj=dict(pairs)
    check(len(obj)==len(pairs),'duplicate JSON key')
    return obj


def read(path):
    obj=json.loads(raw(path),object_pairs_hook=unique,parse_constant=lambda x: float('nan'))
    def visit(x):
        if type(x)==float:
            check(math.isfinite(x),'nonfinite')
        elif isinstance(x,(list,dict)):
            for y in x.values() if isinstance(x,dict) else x:
                visit(y)
    visit(obj)
    return obj


def registration(data):
    pin(data,PLAN_PIN)
    p=json.loads(data)
    for folder,key in [(Path.home(),'home_sha256'),(HERE,'inspected_sha256')]:
        for f,h in p[key].items():
            pin((folder/f).read_bytes(),h)
    check(list(SEEDS)==p['seeds'] and list(LENGTHS)==p['lengths'] and
          list(ARMS)==p['arms'] and list(DELAYS)==p['delays'],'design')
    return p


def receipts():
    pin(raw('RECEIPTS.sha256'),MANIFEST_PIN)
    seen=set()
    for line in raw('RECEIPTS.sha256').decode().splitlines():
        code,f=line.split('  ')
        check(f not in seen,'duplicate receipt')
        seen.add(f)
        pin(raw(f),code)
    check({'PREREGISTRATION.json','NUM.json','WIKI.json','JOINT.json','VERDICTS.json',
           'E_WIKI.csv','E_OSC.csv','DECODE.csv','NVML.json','scan_arrays.npz'}<=seen,'receipts')
    return len(seen)


def cpu_system(t,ds,real):
    # Regenerate inputs without reading any device-produced coefficient.
    rng=np.random.default_rng(210000+100*t+ds[0])
    r=rng.uniform(-.2,.2,size=(4,t,2)).astype(np.float32)
    mag=rng.uniform(.05,.999,(4,t))
    arg=rng.uniform(-math.pi,math.pi,(4,t))
    upstream=rng.uniform(-1,1,size=(4,t,2)).astype(np.float32)
    mag[-1,:]=.999
    arg[-1,:]=math.tau/32
    a=np.empty_like(r)
    a[...,0]=mag*np.cos(arg)
    a[...,1]=mag*np.sin(arg)
    # Real 2x2 operator matrices enable the same matrix-transpose test for
    # independent real channels and for the coupled complex recurrence.
    matrix=np.zeros((4,t,2,2),np.float64)
    matrix[:,:,0,0]=a[:,:,0]
    if real:
        matrix[:,:,1,1]=a[:,:,1]
    else:
        matrix[:,:,1,1]=a[:,:,0]
        matrix[:,:,1,0]=a[:,:,1]
        matrix[:,:,0,1]=-a[:,:,1]
    z=np.empty_like(r,dtype='d')
    adj=upstream.astype('d')
    coef_grad=np.zeros_like(z)
    replay=np.empty_like(z)
    for h,d in enumerate(ds):
        sl=slice(2*h,2*h+2)
        operators=matrix[sl]
        zz=z[sl]
        prev=np.zeros_like(zz)
        u=adj[sl]
        for k in range(t):
            if k>=d:
                prev[:,k]=zz[:,k-d]
            zz[:,k]=r[sl,k]+np.einsum('bij,bj->bi',operators[:,k],prev[:,k])
        for k in range(t-1,d-1,-1):
            u[:,k-d]+=np.einsum('bji,bj->bi',operators[:,k],u[:,k])
        if real:
            coef_grad[sl]=u*prev
        else:
            coef_grad[sl,:,0]=(u*prev).sum(axis=2)
            coef_grad[sl,:,1]=u[...,1]*prev[...,0]-u[...,0]*prev[...,1]
        # Different memory layout and addressing from either the matrix
        # recurrence above or the GPU. Read the oldest state from a FIFO.
        from collections import deque
        fifo=deque(np.zeros((d,2,2)))
        for k in range(t):
            item=(operators[:,k] @ fifo.popleft()[...,None])[...,0]+r[sl,k]
            fifo.append(item)
            replay[sl,k]=item
    check(np.max(np.abs(replay-z))<1e-12,'CPU ring parity')
    return np.stack((z,adj,coef_grad)),replay


def compare_case(row,out,ring,reference,replay,dense):
    check(out.shape==reference.shape and ring.shape==reference.shape[1:] and
          out.dtype==ring.dtype==np.float32,'shape or dtype')
    def ratio(a):
        return np.amax(np.abs(out-a),2)/np.clip(np.amax(np.abs(a),2),1e-30,None)
    rel=ratio(reference)
    check(np.isfinite(rel).all() and np.allclose(rel,row['cpu_rel'],atol=1e-12,rtol=0),'CPU relative error')
    e=float(np.max(np.abs(out[0]-ring)))
    h=float(np.max(np.abs(out[0]-replay)))
    check(e==row['ring_abs'] and abs(h-row['cpu_ring_abs'])<1e-12,'ring error')
    check(np.max(np.abs(replay-ring))<1e-5,'incremental vs CPU')
    if dense is not None:
        check(dense.dtype==np.float64 and dense.shape==out.shape and
              np.amax(np.abs(dense-reference))<1e-10,'dense vs CPU')
        check(np.array_equal(ratio(dense),row['dense_rel']),'dense relative error')
    return rel.max(axis=1),e,h


def kernel_evidence(compiled):
    num=read('NUM.json')
    pin(raw('scan_arrays.npz'),num['arrays'])
    records=read('CPU_REPLAY.json')
    cases=[(t,(d,d),False) for t in LENGTHS for d in DELAYS]
    cases+=[(t,p,r) for t in LENGTHS for p in BANKS for r in [True,False] if p!=(1,1) or r]
    check(len(records)==len(num['cases'])==len(cases),'case count')
    peaks={k:np.zeros((3,2)) for k in ['cpu_rel','dense_rel']}
    peak_step=peak_cpu=0.
    all_ok=True
    with np.load(HERE/'scan_arrays.npz',allow_pickle=False) as data:
        check(len(data.files)==160,'array count')
        for i,row in enumerate(records):
            check({k:v for k,v in row.items() if k not in ['cpu_rel','cpu_ring_abs']}==num['cases'][i],'raw errors')
            t,ds,real=row['t'],tuple(row['delays']),row['real']
            check((t,ds,real) in cases,'unexpected configuration')
            cases.remove((t,ds,real))
            check(len(row['kernels'])==2,'launch count')
            for direction,ident in zip(['forward','vjp'],row['kernels']):
                meta=compiled[ident]
                check((meta['direction'],meta['t'],tuple(meta['delays']),meta['real'],meta['channels'])==
                      (direction,t,ds,real,8),'compiled trace')
            base=not real and ds[0]==ds[1]
            dense=data['dense'+str(i)] if base else None
            diff,step,cpu=compare_case(row,data['out'+str(i)],data['ring'+str(i)],
                                       *cpu_system(t,ds,real),dense)
            all_ok &= bool(diff[0].max()<1e-5 and diff[1:].max()<1e-4 and max(cpu,step)<1e-5)
            if base:
                for k in peaks:
                    peaks[k]=np.maximum(peaks[k],np.max(row[k],axis=1))
                peak_step=max(peak_step,step)
                peak_cpu=max(peak_cpu,row['cpu_ring_abs'])
    check(not cases,'grid holes')
    numbers={k:v.tolist() for k,v in peaks.items()}
    numbers.update(ring_abs=peak_step,cpu_ring_abs=peak_cpu)
    worst=np.maximum(*peaks.values())
    return numbers,{'A.forward':bool(worst[0].max()<1e-5),'A.vjp':bool(worst[1:].max()<1e-4),
                    'A.ring':max(peak_step,peak_cpu)<1e-5,
                    'A.resources':all(x['warps']==1 and not x['spills'] and not x['shared']
                                      for x in compiled.values())},all_ok


def integrate(points):
    total=0
    for (t,w,_),(end,p,_) in zip(points,points[1:]):
        check(0<end-t and min(w,p)>0,'time or power')
        total+=(end-t)*(w+p)
    return points[-1][0]-points[0][0],total


def energy_fields(ns,area):
    sec=ns*1e-9
    joules=area/2000000000000
    return dict(seconds=sec,joules=joules,nvml_avg_power_w=joules/sec,energy_wh_run=joules/3600)


def telemetry(p):
    source=read('NVML.json')
    compiled={}
    meters={}
    previous=p['sealed_ns']
    for name,tag in [('initial','NUM.1'),('NUM','NUM.2'),('WIKI','WIKI.1'),('JOINT','JOINT.1')]:
        run=read(tag+'.run.json')
        post,code,used=map(int,raw(tag+'.post_mib').split())
        check(run['tag']==tag and run['plan']==PLAN_PIN and run['triton']=='3.9.0' and
              run['state']=='ok' and run['guard'] and run['device']=='NVIDIA GeForce RTX 3080 Laptop GPU','worker')
        check(run['cleanup_bytes']==0 and code==0 and 0<=used<50,'cleanup')
        check(previous<run['started']<run['ended']<post,'guard ordering')
        previous=post
        for f,pinval in run['source'].items():
            path='initial_numeric/'+f if name=='initial' and f.startswith('triton_') else f
            pin(raw(path),pinval)
        power=tag+'.power.json'
        pin(raw(power),run['power'])
        if name=='initial':
            pin(raw('initial_numeric/NUM.json'),run['result'])
            pin(raw('initial_numeric/scan_arrays.npz'),read('initial_numeric/NUM.json')['arrays'])
            continue
        pin(raw(name+'.json'),run['result'])
        meta=run['compiled']
        check(all(v['registers']>0 and v['direction'] in ['step','forward','vjp'] for v in meta.values()),'compiler')
        if name!='NUM':
            coverage={(v['t'],tuple(v['delays']),v['real'],v['direction']) for v in meta.values() if v['channels']==128}
            for t in LENGTHS if name=='WIKI' else (64,):
                for pair in BANKS:
                    for r in [True,False]:
                        for d in ['forward','vjp']:
                            check((t,pair,r,d) in coverage,'missing bank')
        for h,m in meta.items():
            check(h not in compiled or compiled[h]==m,'compiler collision')
            compiled[h]=m
        record=read(power)
        trace=record['trace']
        peak=max(x[2] for x in trace)
        ref=dict(**energy_fields(*integrate(trace)),raw=power,peak_nvml_bytes=peak,post_mib=used,
                 cleanup_bytes=0,meters={})
        pos=0
        last=trace[0][0]
        for key,m in record['meters'].items():
            check(key not in meters and key.startswith(name+'/'),'duplicate meter')
            area=ns=count=0
            decoded=key.endswith('/decode')
            for start,stop in m['intervals']:
                check(last<start[0]<stop[0]<trace[-1][0],'interval')
                check(not decoded or ns<650000000,'extra decode repeat')
                last=stop[0]
                while trace[pos][0]<=start[0]:
                    pos+=1
                subset=[start]
                while trace[pos][0]<stop[0]:
                    subset.append(trace[pos])
                    pos+=1
                subset.append(stop)
                elapsed,energy=integrate(subset)
                ns+=elapsed
                area+=energy
                count+=len(subset)
            n=len(m['intervals'])
            check((decoded and ns>=650000000) or (not decoded and n==1),'measurement window')
            quantity=32*n if decoded else 2048*(128 if name=='WIKI' else 512)
            entry=energy_fields(ns,area)
            entry.update(tokens=quantity,samples=count,energy_tok_per_j=quantity/entry['joules'],
                         energy_j_per_tok=entry['joules']/quantity)
            check(dict(**entry,intervals=m['intervals'])==m,'meter reconstruction')
            ref['meters'][key]=meters[key]=entry
        check(source[name]==ref,'NVML summary')
    check(set(source)=={'NUM','WIKI','JOINT'} and len(meters)==96,'telemetry coverage')
    return compiled,meters


def wiki_bytes(plan):
    splits={}
    for f in plan['home_sha256']:
        if f.endswith('.parquet'):
            key=Path(f).name.partition('-')[0]
            column=parquet.ParquetFile(Path.home()/f).read(columns=['text'])['text']
            splits[key]=b'\n'.join(x.encode('utf8') for x in column.to_pylist() if x.strip())
    return splits


def batch_pins(splits,seed,t,is_joint):
    sequence=random.Random(seed*1000+(7 if is_joint else t))
    def sample(n,context,split):
        buf=splits[split]
        pos=np.array([sequence.randrange(len(buf)-context) for _ in range(n)],dtype='i8')
        mat=np.frombuffer(buf,dtype='u1')[pos[:,None]+np.arange(context+1)]
        return fingerprint(mat.astype('<i8').tobytes())
    batch={'train':sample(8192 if is_joint else 262144//t,t,'train')}
    for length in LENGTHS[:-1] if is_joint else (t,):
        batch[f'val{length}']=sample(32,length,'validation')
        batch[f'test{length}']=sample(64,length,'test')
    if is_joint:
        rng=random.Random(seed+10000)
        a,b=np.array([(rng.randint(0,31),rng.choice(range(1,16,2))) for _ in range(8192)]).T
        training=(a[:,None]+np.arange(65)*b[:,None])&31
        batch['osc']=fingerprint(training.astype('<i8').tobytes())
        batch['grid']=fingerprint(oscillator().astype('<i8').tobytes())
    return batch


def oscillator():
    row=np.arange(256)[:,None]
    return ((row//8)+np.arange(513)*(1+2*(row%8)))&31


def average(xs,n):
    check(len(xs)==n and min(xs)>=0 and all(map(math.isfinite,xs)),'loss vector')
    return math.fsum(xs)/n


def check_row(row,expected):
    check(row=={k:str(v) for k,v in expected.items()},'CSV differs from raw evidence')


def check_csv(file,expected):
    with (HERE/file).open(newline='') as stream:
        reader=csv.DictReader(stream)
        check(len(reader.fieldnames)==len(set(reader.fieldnames)),'CSV header')
        actual=list(reader)
    check(len(actual)==len(expected),'CSV length')
    for a,b in zip(actual,expected):
        check_row(a,b)


def observations(plan,meters):
    corpora=wiki_bytes(plan)
    wiki=[]
    joint=[]
    decode=[]
    targets=oscillator()[:,1:]
    for name in ['WIKI','JOINT']:
        extra=name=='JOINT'
        runs=iter(read(name+'.json'))
        for li in [5] if extra else range(5):
            t=64 if extra else LENGTHS[li]
            for si,seed in enumerate(SEEDS):
                pins=batch_pins(corpora,seed,t,extra)
                paired=set()
                final=set()
                for order in range(4):
                    r=next(runs)
                    arm=ARMS[(si+li+order)%4]
                    key='/'.join([name,str(t),str(seed),arm])
                    check((r['key'],r['seed'],r['t'],r['arm'],r['data'])==(key,seed,t,arm,pins),'pair schedule')
                    check(r['params']==(604192 if extra else 595968),'parameter budget')
                    paired.add((r['initial'],r['embedding']))
                    final.add(r['final'])
                    check(all(re.fullmatch('[0-9a-f]{64}',r[k]) for k in ['initial','embedding','final']),'state hash')
                    n=512 if extra else 128
                    average(r['losses'],n)
                    meter=meters.pop(key)
                    row=dict(key=key,seed=seed,arm=arm,initial=r['initial'],embedding=r['embedding'],final=r['final'],
                             params=r['params'],steps=n,ms_step=meter['seconds']*1000/n,
                             batches=fingerprint(b''.join(pins[m].encode() for m in sorted(pins))),**meter)
                    if extra:
                        seq=np.frombuffer(bytes.fromhex(r['greedy']),'u1').reshape(256,511)
                        check(seq.max()<32 and list(r['scores'])==list(map(str,LENGTHS[:4])),'rollout')
                        correct=np.logical_and.accumulate(seq==targets[:,1:],axis=1)
                        for length in LENGTHS[:4]:
                            score=r['scores'][str(length)]
                            guess=np.frombuffer(bytes.fromhex(score['teacher']),'u1').reshape(256,length)
                            check(guess.max()<32,'oscillator alphabet')
                            hits=np.count_nonzero(guess[:,1:]==targets[:,1:length])
                            joint.append(dict(**row,T=length,valid_nll=average(score['valid'],32),
                                test_nll=average(score['test'],64),osc_nll=average(score['osc'],256),
                                tf_hits=hits,tf_total=(length-1)*256,greedy_exact=int(correct[:,length-2].sum()),
                                greedy_total=256))
                    else:
                        wiki.append(dict(**row,T=t,valid_nll=average(r['valid'],32),test_nll=average(r['test'],64)))
                        check(('decode' in r)==(t>=512),'decode schedule')
                        if t>=512:
                            d=r['decode']
                            check(len(d['first'])==len(d['parallel'])==256 and len(d['bytes'])==32 and
                                  0<=min(d['bytes'])<=max(d['bytes'])<256 and
                                  d['bytes'][0]==int(np.argmax(d['first'])),'greedy decode')
                            kv=(t+31)*2*128*2
                            sizes=[kv]*4 if arm==ARMS[0] else [512*max(pair) for pair in BANKS]
                            if arm==ARMS[3]:
                                sizes[3]=kv
                            check(d['cache_bytes']==sizes,'cache capacity')
                            delta=float(np.abs(np.subtract(d['first'],d['parallel'])).max())
                            m=meters.pop(key+'/decode')
                            decode.append(dict(key=key+'/decode',T=t,arm=arm,seed=seed,cache_bytes=sum(sizes),
                                               first_max_abs=delta,ms_byte=m['seconds']*1000/m['tokens'],**m))
                check(len(paired)==1 and len(final)==4,'paired initialization or duplicate model')
        check(next(runs,None) is None,'extra fit')
    check(not meters,'unused measurements')
    check_csv('E_WIKI.csv',wiki)
    check_csv('DECODE.csv',decode)
    check_csv('E_OSC.csv',joint)
    return wiki,decode,joint


def expected_verdicts(wiki,decode,joint,numbers,gates,compiled):
    match=dict(gates,**{'B.match':True})
    good=all(match.values())
    race={}
    for challenger in ARMS[1:]:
        metrics={}
        passes={512:True,1024:True}
        for table,field,key in [(wiki,'test_nll','test_nll'),(wiki,'ms_step','ms_step'),
                (wiki,'energy_tok_per_j','train_tok_J'),(decode,'ms_byte','ms_byte'),
                (decode,'energy_tok_per_j','decode_tok_J')]:
            cells={}
            for r in table:
                cells.setdefault((r['seed'],r['T']),{})[r['arm']]=r[field]
            first=None
            count=0
            gap={}
            streak=True
            for t in reversed(sorted({k[1] for k in cells})):
                deltas=[]
                for s in SEEDS:
                    values=cells[s,t]
                    alt,base=values[challenger],values[ARMS[0]]
                    delta=(alt-base) if 'energy' in field else (base-alt)
                    count+=int(delta>0)
                    deltas.append(delta)
                gap[str(t)]=deltas
                streak=streak and min(deltas)>0
                if streak:
                    first=t
                if t in passes:
                    passes[t] &= streak
            metrics[key]=dict(margins=gap,T_star=first,passed=(count==len(cells)),wins=count,total=len(cells))
        race[challenger]=dict(metrics=metrics,T_star=min([k for k in passes if passes[k]],default=None),
                             dominance=good and all(j['passed'] for j in metrics.values()))
    exact={}
    for arm in ARMS:
        exact[arm]=sum(r['greedy_exact'] for r in joint if r['arm']==arm)==12*256
    misses=sum(r['greedy_exact']!=256 for r in joint if r['T']==512 and r['arm'] in ARMS[:2])
    match['B.osc_unique']=exact[ARMS[2]] and misses==6
    return dict(preregistration=PLAN_PIN,numerical=numbers,compiled=len(compiled),gates=match,
                race=race,osc_exact=exact)


def verdict_check(actual,expected):
    check(json.dumps(actual,sort_keys=True,allow_nan=False)==json.dumps(expected,sort_keys=True,allow_nan=False),
          'unrounded decisions')


def evaluate(check_pins=True):
    check(raw('PREREGISTRATION.sha256').decode()==PLAN_PIN+'  PREREGISTRATION.json\n','registration seal')
    p=registration(raw('PREREGISTRATION.json'))
    n=receipts() if check_pins else 0
    for f in HERE.glob('*.py'):
        check(not any(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(f.read_bytes()))),'bare assertion')
    compiled,meters=telemetry(p)
    numbers,gates,supplement=kernel_evidence(compiled)
    rows=observations(p,meters)
    verdict=expected_verdicts(*rows,numbers,gates,compiled)
    verdict_check(read('VERDICTS.json'),verdict)
    return dict(status='PASS',receipts=n,registration=PLAN_PIN,configurations=65,compiled=len(compiled),
                mixed_and_real_within_bounds=supplement,csv_rows=list(map(len,rows)),reintegrated_meters=96,
                verdicts=fingerprint(raw('VERDICTS.json'))),rows,verdict


if __name__=='__main__':
    print(json.dumps(evaluate()[0],sort_keys=True))
