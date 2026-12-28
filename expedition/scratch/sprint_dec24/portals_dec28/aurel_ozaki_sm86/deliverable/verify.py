"""Check coverage and recompute energy, effective throughput, and gate outcomes."""
import ast
import hashlib
from itertools import product
import json
from math import exp, isclose, isfinite
from pathlib import Path
from statistics import mean, median

root = Path(__file__).resolve().parent


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def rows(name):
    return [json.loads(line) for line in (root/(name+'.jsonl')).read_text().splitlines()]


def near(a,b):
    require(isclose(a,b,rel_tol=1e-10,abs_tol=1e-14),f'{a} vs {b}')


def check_power(r):
    samples = r['samples']
    require(len(samples)>=2 and min(min(pair) for pair in samples)>0,'invalid sample')
    s = sum(dt for dt,_ in samples)
    j = sum(dt*w for dt,w in samples)
    near(r['energy_j'],j)
    near(r['nvml_avg_power_w'],j/s)
    near(r['us'],s*1e6/r['count'])
    if 'tok_j' in r:
        near(r['tok_j'],r['count']/j)
    if 'gflop_j' in r:
        ops = 2*r['m']*r['n']*r['k']*r['count']
        near(r['gflop_j'],ops/1e9/j)
        if 'tflops' in r:
            near(r['tflops'],ops/s/1e12)


def grid():
    info,*data = rows('bench')
    shapes = [(2560,2560),(2560,9728),(1536,8960),(3072,12288)]
    methods = ['SGEMM','TF32','HalfFloat','HGEMM','Oz2','Oz3','Oz3Long']
    keys = list(product(shapes,('heavy','null'),(1,8,16,64,256)))
    table = {((r['n'],r['k']),r['kind'],r['m'],r['method']):r for r in data}
    require(len(data)==len(table)==280 and '3080' in info['device'],'grid size')
    for r in data:
        check_power(r)
        require(0<=r['l2']<1 and 0<=r['max_ulp']<2**32,'numerics')
    for method in methods:
        v = [table[*key,method] for key in keys]
        print(method,'worst L2',max(r['l2'] for r in v),'max ULP',max(r['max_ulp'] for r in v))
    for m in [1,8,16,64,256]:
        cases = [key for key in keys if key[1:]==('heavy',m)]
        ratios = [table[*k,'TF32']['l2']/table[*k,'Oz3']['l2'] for k in cases]
        errs = [table[*k,'Oz3']['l2'] for k in cases]
        print('precision',m,max(errs),min(ratios),sum(e<1e-6 and q>100 for e,q in zip(errs,ratios)))
    for method in ('Oz2','Oz3'):
        for group in ((1,),(64,256)):
            v = [(table[*k,'SGEMM'],table[*k,method]) for k in keys if k[2] in group]
            wins = [a['us']>b['us'] and a['gflop_j']<b['gflop_j'] for a,b in v]
            print(method,group,sum(wins),len(v),median(b['us']/a['us'] for a,b in v),
                  median(b['gflop_j']/a['gflop_j'] for a,b in v))


def transfer():
    data = rows('transfer')
    quality = {r['arm']:r for r in data if 'ppl' in r}
    timing = {(r['arm'],r['trial']):r for r in data if 'trial' in r}
    errors = {(r['kind'],r['arm']):r for r in data if 'output_l2' in r}
    require(len(data)==29 and len(quality)==5 and len(timing)==12 and len(errors)==12,'transfer grid')
    for r in quality.values():
        require(r['tokens']==4096 and r['packed_layers']==(0 if r['arm']=='fp16' else 196),'coverage')
        near(exp(r['nll']),r['ppl'])
        require(0<=r['kl']<1,'KL')
    for r in timing.values():
        check_power(r)
    def latency(arm):
        return median(timing[arm,i]['us'] for i in range(3))
    for kind,arm in product(('real','heavy','null'),('nf4','norm','tail','adaptive')):
        require(0<errors[kind,arm]['output_l2']<1,'output')
    tail = quality['tail']
    require(tail['extra']==quality['norm']['extra']>0,'matched bytes')
    base = 28*(2*1536*1536+2*256*1536+3*8960*1536)*34//64
    delta = latency('tail')/latency('adaptive')-1
    print('tail',tail['ppl'],tail['kl'],delta,tail['extra']/base,
          tail['ppl']<=8.64 and delta<.08 and tail['extra']/base<.08)
    v4 = rows('dory')
    require(len(v4)==18,'v4 coverage')
    for r in v4:
        check_power(r)
        require(isfinite(r['l2']) and r['l2']<1,'v4 error')
    for m in (1,8):
        for arm in ('turbo','tail','norm'):
            trials = [r for r in v4 if r['arm']==arm and r['m']==m]
            require(sorted(r['trial'] for r in trials)==[0,1,2],'trials')
            print('Dory',m,arm,median(r['us'] for r in trials),trials[0]['l2'])


def fields():
    data = rows('wave')
    require(len(data)==12,'wave')
    for arm in ('damped','dense','undamped','permuted'):
        v = [r for r in data if r['arm']==arm]
        require(sorted(r['seed'] for r in v)==[11,22,33],'seeds')
        require(all(r['bytes']==(19588 if arm=='dense' else 19620) and
                    r['parity_max']<0.0002 and 0<=r['accuracy']<=1 for r in v),'parameters')
        print(arm,mean(r['accuracy'] for r in v))
    require(.80<rows('span')[0]['aligned']<.81,'span')


def extra():
    real = rows('real')
    require(len(real)==35 and len({(r['method'],r['m']) for r in real})==35,'real grid')
    for r in real:
        check_power(r)
    windows = rows('windows')
    require(len(windows)==40,'windows')
    for r in rows('transfer'):
        if 'ppl' in r:
            part = [v for v in windows if v['arm']==r['arm']]
            require(sorted(v['window'] for v in part)==list(range(8)),'missing context')
            for k in ('nll','kl'):
                near(r[k],mean(v[k] for v in part))
    steady = rows('steady')
    require(len(steady)==30 and len([v for v in steady if 'arm' in v])==18,'settling check')
    for r in steady:
        check_power(r)
    for m,kind in product((64,256),('heavy','null')):
        d = {v['method']:v for v in steady if v['m']==m and v.get('kind')==kind}
        print('steady',m,kind,[(a,round(d[a]['us'],3),round(d[a]['gflop_j'],3))
                               for a in ('SGEMM','Oz2','Oz3')])
    require(rows('graph')==[dict(arcs=420,pairs=4096,agree=4096)],'graph')
    for r in rows('runs'):
        require(r['allocated']==0 and r['peak_MiB']<5120 and r['exit_MiB']<50,'memory')
        near(r['s']*r['nvml_avg_power_w'],r['energy_j'])


if __name__=='__main__':
    for path in root.glob('*.py'):
        require(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(path.read_text()))),path)
    grid()
    transfer()
    fields()
    extra()
    manifest = root/'SHA256SUMS'
    if manifest.exists():
        inventory = {}
        for line in manifest.read_text().splitlines():
            digest,name = line.split('  ',1)
            inventory[name] = digest
        require(inventory=={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                            for p in root.iterdir() if p!=manifest},'manifest')
    print('verified')
