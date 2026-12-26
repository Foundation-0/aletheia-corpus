"""Stdlib CPU replay from sufficient statistics in results.json. No tensor imports."""
import ast
import hashlib
import json
import math
import os
from pathlib import Path
import random
from statistics import fmean

ROOT = Path(__file__).resolve().parent
LAYERS = [1,2,6,9,13,18,24]
SIZES = [256,128,64]
ALL = [3584,4352,4480,4608,6400]
MAIN = [3584,4480,6400]
MODES = ['token','document']
FIT = ['coact_kmeans','coact_spectral_or_doc']
SEEDS = [329,330,331]
NULLS = [f'random_{s}' for s in SEEDS]
BASE = ['identity','energy_sorted'] + NULLS
LEARNED = [f'{name}_{b}' for name in FIT for b in SIZES]
ORACLE = 'neuron_oracle'
C = 8960
P = list(range(C))
MAN = ROOT.parent/'crystalline_context_s1/manifest_b.json'
SOURCE = 'afad53febf8ec0b6d1fc817f1fc36052d1bf88e25444041368e2c7e0bc191fd4'
WEIGHT = 'a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796'


class Invalid(ValueError):
    pass


def require(ok, msg):
    if not ok:
        raise Invalid(msg)


def close(x,y):
    return math.isclose(x,y,rel_tol=2e-14,abs_tol=1e-15)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def envelope(d, manifest):
    require(d['schema']=='lpi329.v1' and d['offline'] is True and d['cloud_usd']==0, 'offline')
    require(d['random_seeds']==SEEDS and d['columns']==['rse','union8','union32'],'controls')
    m = d['meta']
    require(m['model']==manifest['model'] and m['manifest_sha256']==SOURCE and
            m['weights_sha256']==WEIGHT and m['tf32'] is False and m['precision']=='float32','source')
    require(m['layers']==LAYERS==[x['layer'] for x in d['layers']], 'depth')
    require((m['t_first'],m['t_last'],m['tokens_per_split'])==(1,255,8160),'sink')
    ids = m['fit']+m['eval']
    require(len(m['fit'])==32 and not set(m['fit']).intersection(m['eval']), 'overlap')
    require(m['seed']==329 and ids==random.Random(329).sample(range(600),64),'sampling')
    docs = [manifest['c4']['docs_b'][i] for i in ids]
    require(len({x['host_sha256'] for x in docs})==len({tuple(x['tokens'][:256]) for x in docs})==64,
            'document leak')


def telemetry(gpu):
    require(set(gpu)=={'harvest',*map(str,LAYERS)},'GPU coverage')
    require(0<gpu['harvest']['forward_s']<=min(60,gpu['harvest']['seconds']),'forward budget')
    for record in gpu.values():
        require(0<record['seconds']<240 and record['samples']>0 and record['peak_bytes']>0,'runtime')
        require(0<record['peak_c']<70 and 0<record['post_c']<70,'heat')
        require(record['allocated_bytes']==0 and 0<=record['post_mib']<50,'exit')


def geometry(layer):
    orders = layer['orders']
    require(set(orders)==set(layer['invariance'])==set(BASE+LEARNED),'order inventory')
    require(orders['identity']==P,'pretrained order')
    require(set(layer['coherence'])==set(LEARNED),'fit inventory')
    for seed,name in zip(SEEDS,NULLS):
        require(orders[name]==random.Random(seed).sample(P,C),'null permutation')
    for key,p in orders.items():
        require(len(p)==C and set(p)==set(P) and all(type(i)==int for i in p), 'bijection')
        if key in LEARNED:
            b = int(key.split('_')[-1])
            require(C%b==0 and all(p[j:j+b]==sorted(p[j:j+b]) for j in range(0,C,b)),'balanced groups')
            hist = layer['coherence'][key]
            require(len(hist)==8 and all(0<x<=1 for x in hist),'training trace')
        inv = layer['invariance'][key]
        require(0<=inv['global_l2']<=inv['max_token']<=1e-5,'full width')


def observation(r):
    b,w,mode = r['block'],r['width'],r['mode']
    unit = 128 if (b,w)==(256,4480) else b
    require(b in (1,*SIZES) and w in (ALL if b in (1,256) else MAIN) and w%unit==0,'tile width')
    require(mode in MODES and (b!=1 or mode=='token'),'scope')
    x = r['by_doc']
    require(len(x)==32 and all(math.isfinite(a) and a>=0 for a in x),'doc values')
    mse = fmean(x)
    require(mse>0 and close(mse,r['rse']), 'mean rse')
    u = r['union_channel_counts']
    a,z = u['8'],u['32']
    n = 255 if mode=='token' else 1
    require(len(a)==4 and len(z)==1 and all(type(t)==int and t%unit==0 and w*n<=t<=C*n
                                         for t in a+z),'union range')
    require(max(a)<=z[0]<=sum(a),'union nesting')
    return [mse,fmean(a)/(C*n),z[0]/(C*n)]


def replay(layers):
    cells = {}
    expected = {(1,w,'token',ORACLE) for w in ALL}
    for b in SIZES:
        expected.update((b,w,m,k) for w in (ALL if b==256 else MAIN)
                        for m in MODES for k in BASE+[f'{name}_{b}' for name in FIT])
    for layer in layers:
        geometry(layer)
        rows = layer['rows']
        ix = {(r['block'],r['width'],r['mode'],r['order']):r for r in rows}
        require(len(ix)==len(rows) and set(ix)==expected,'factorial coverage')
        for b,w,m,k in sorted(ix):
            row = ix[b,w,m,k]
            v = observation(row)
            widths = ALL if b in (1,256) else MAIN
            if w!=widths[0]:
                prev = ix[b,widths[widths.index(w)-1],m,k]['union_channel_counts']
                for batch in ('8','32'):
                    require(all(a<=z for a,z in zip(prev[batch],row['union_channel_counts'][batch])),
                            'nested widths')
            if k in NULLS:
                if k!=NULLS[0]:
                    continue
                v = list(map(fmean,zip(*(observation(ix[b,w,m,j]) for j in NULLS))))
                k = 'random_perm'
            name = k.removesuffix('_'+str(b))
            cells.setdefault(f'{m}/{b}/{w}/{name}',[]).append(v)
    return cells


def check_cells(cells, saved):
    require(set(cells)==set(saved),'cell count')
    for key,matrix in cells.items():
        ref = saved[key]
        require(len(ref['values'])==7,'layer count')
        for x,y in zip(matrix+[list(map(fmean,zip(*matrix)))],ref['values']+[ref['average']]):
            require(len(y)==3 and all(close(a,b) for a,b in zip(x,y)), 'aggregate '+key)


def gates(cells, decision):
    tests = decision['tests']
    require(len(tests)==24,'gate count')
    gain, promote = [],False
    for m in MODES:
        for b in SIZES:
            def values(w,k):
                return [v[0] for v in cells[f'{m}/{b}/{w}/{k}']]
            for k in FIT:
                ok = fmean(values(4480,k))<=.08 or fmean(values(6400,k))<=.05
                for w in (3584,4480):
                    rows = [t for t in tests if (t['mode'],t['block'],t['order'],t['width'])==(m,b,k,w)]
                    require(len(rows)==1,'gate coverage')
                    t = rows[0]
                    a,e,x = values(w,'identity'),values(w,'energy_sorted'),values(w,k)
                    wins = sum(min(i,j)/u>=2 for i,j,u in zip(a,e,x))
                    g = fmean(e)/fmean(x)
                    require(wins==t['wins'] and ok is t['absolute'] and close(g,t['ratio_energy'])
                            and close(fmean(a)/fmean(x),t['ratio_id']), 'gate math')
                    promote |= ok and wins>=5
                    if k=='coact_kmeans':
                        gain.append(g)
    verdict = 'PROMOTE_TO_MODAL_DESIGN' if promote else ('ISOTROPIC_NEGATIVE' if max(gain)<1.3 else 'INCONCLUSIVE')
    require(decision['verdict']==verdict,'verdict')
    return verdict, max(gain)


def planted(d, manifest, cells):
    # Mutate decoded values after the SHA check. Each targeted validator must reject.
    found = []
    def fault(label, obj, key, value, fn, *args):
        original = obj[key]
        try:
            obj[key] = value
            fn(*args)
        except Invalid:
            found.append(label)
        else:
            raise Invalid('undetected '+label)
        finally:
            obj[key] = original
    m = d['meta']
    for name,obj,key,bad in [('online',d,'offline',False),('spend',d,'cloud_usd',1),
                             ('seed',m,'seed',7),('leak',m['eval'],0,m['fit'][0]),
                             ('sink',m,'t_first',0),('short',m,'t_last',254),
                             ('weights',m,'weights_sha256','0'*64),('null',d,'random_seeds',[329]*3)]:
        fault(name,obj,key,bad,envelope,d,manifest)
    gpu = d['gpu']
    for k,bad in [('forward_s',60.01),('peak_c',70),('post_mib',50),('allocated_bytes',1)]:
        fault(k,gpu['harvest'],k,bad,telemetry,gpu)
    layer = d['layers'][0]
    p = layer['orders']['coact_kmeans_64']
    fault('duplicate',p,0,p[1],geometry,layer)
    fault('equivalence',layer['invariance']['identity'],'max_token',.000011,geometry,layer)
    fault('missing-fit',layer['coherence'],'coact_kmeans_64',[],geometry,layer)
    fault('missing-row',layer,'rows',layer['rows'][:-1],replay,[layer])
    r = layer['rows'][0]
    for k,bad in [('rse',r['rse']*2),('by_doc',r['by_doc'][:-1]),('width',3),('mode','document')]:
        fault(k,r,k,bad,observation,r)
    fault('union8',r['union_channel_counts']['8'],0,0,observation,r)
    fault('union32',r['union_channel_counts']['32'],0,8960*255+1,observation,r)
    fault('mean',next(iter(d['cells'].values()))['average'],0,-1,check_cells,cells,d['cells'])
    fault('wins',d['decision']['tests'][0],'wins',8,gates,cells,d['decision'])
    fault('verdict',d['decision'],'verdict','bogus',gates,cells,d['decision'])
    require(len(found)>=10,'fault count')
    return found


def main():
    require(os.environ.get('CUDA_VISIBLE_DEVICES')=='' and os.environ.get('HF_HUB_OFFLINE')=='1','CPU offline')
    for path in ROOT.glob('*.py'):
        require(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(path.read_bytes()))),'bare assert')
    require(sha(MAN)==SOURCE,'manifest digest')
    path = ROOT/'results.json'
    require((ROOT/'results.sha256').read_text()==sha(path)+'  results.json\n','digest')
    manifest = json.loads(MAN.read_bytes())
    d = json.loads(path.read_bytes())
    envelope(d,manifest)
    telemetry(d['gpu'])
    cells = replay(d['layers'])
    check_cells(cells,d['cells'])
    verdict,gain = gates(cells,d['decision'])
    found = planted(d,manifest,cells)
    print(json.dumps(dict(verdict=verdict, best_gain=gain, cells=len(cells), layers=LAYERS,
         rows=sum(len(l['rows']) for l in d['layers']), assertions=0, rejected=len(found),
         faults=found, sha256=sha(path)),sort_keys=True))


if __name__=='__main__':
    main()
