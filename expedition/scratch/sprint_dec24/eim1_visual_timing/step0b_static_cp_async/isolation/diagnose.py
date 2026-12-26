"""Post-gate mechanism controls. These measurements never feed the fitted model."""
import csv
from collections import defaultdict
from pathlib import Path
import sys
from statistics import median
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from generate import kit, dial, lower, need, registry, shard, SHARDS
from score_step0b import load, rows

def cases():
    for n in range(72,85):
        for r,w in [(1,1),(2,1),(3,1),(4,1),(4,2),(4,3),(4,4)]:
            for tag,order in [('batch6',dial.grouped_order(n,6)),('lag3',kit.lag_order(n,3))]:
                ops,pre=lower(n,6,order,False)
                need(pre==0,'unexpected group cap')
                yield (n,512*r,512*w,tag),(6,r,w,ops)

def adapt(name,changes):
    # Reuse the guarded harness and device primitives, padding every slot to 2 KiB.
    src=(HERE.parent/name).read_text()
    for old,new in changes:
        need(src.count(old)==1,'source drift '+old)
        src=src.replace(old,new)
    (HERE/name).write_text(src)

def generate():
    keys=[key for _,key in cases()]
    make_warp()
    adapt('benchmark.cu',[('i*k.read+j','i*4+j'),('(k.read==1 || k.read==4)','(k.read>=1 && k.read<=4)'),
                          ('(k.sink==1 || k.sink==k.read)','(k.sink>=1 && k.sink<=k.read)')])
    (HERE/'registry.inc').write_text(registry(keys))
    (HERE/'generated').mkdir(exist_ok=True)
    for j in range(SHARDS):
        (HERE/f'generated/k{j}.cu').write_text(shard(keys,j).replace('__shared__ uint4 ring[','__shared__ uint4 ring[768+0*'))

def make_warp():
    adapt('warp.cuh',[('R*Slot+j)),','4*Slot+j)),'),('R*Slot+j)) :','4*Slot+j)) :'),('R*I','4*I'),
        ('W==1 ? acc[0] : (acc[0]|acc[1]|acc[2]|acc[3])',
         'acc[0] | (W>=2 ? acc[1] : 0u) | (W>=3 ? acc[2] : 0u) | (W>=4 ? acc[3] : 0u)')])

def analyze():
    official=load()
    samples=defaultdict(list)
    with (HERE/'samples.csv').open(newline='') as f:
        for row in csv.DictReader(f):
            if row['phase']=='shuffle':
                samples[int(row['kernel'])].append(int(row['cycles']))
    pair=defaultdict(dict)
    for uid,((n,r,w,order),_) in enumerate(cases()):
        need(len(samples[uid])==31 and min(samples[uid])>100,'diagnostic coverage')
        pair[n,r,w][order]=median(samples[uid])
    with (HERE/'contrast.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow('n read_bytes sink_bytes batch6 lag3 batch_minus_lag batch_over_lag_pct'.split())
        for (n,r,w),t in pair.items():
            x,y=t['batch6'],t['lag3']
            out.writerow([n,r,w,x,y,x-y,f'{100*(x/y-1):.6f}'])
            if n==80 or r==w==2048:
                print(f'N={n} R={r} W={w} batch6={x} lag3={y} delta={x-y} excess={100*(x/y-1):.6f}%')
    hold=[r for r in rows('predictions.csv') if r['arm']=='static' and r['split']=='holdout']
    drifts=[]
    official_samples=defaultdict(list)
    for row in rows('samples.csv'):
        if row['phase']=='shuffle':
            official_samples[int(row['kernel'])].append(int(row['cycles']))
    noise=[]
    for r in hold:
        k=int(r['kernel'])
        t=official['shuffle',k]
        drifts.append(100*abs(official['repeat',k]/t-1))
        noise.append(100*median(abs(x/t-1) for x in official_samples[k]))
    print('held-out median relative MAD (%)',median(noise))
    print('repeat vs shuffled median/max absolute change (%)',median(drifts),max(drifts))
    for i in [252,254]:
        print('primary kernel',i,'min/median/max',min(official_samples[i]),median(official_samples[i]),max(official_samples[i]))
    for s in (True,False):
        subset=[float(r['abs_pct']) for r in hold if (int(r['b'])<=7)==s]
        print('primary B<=7' if s else 'primary B>=8',len(subset),'median error (%)',median(subset))
    for b in range(1,9):
        d=[r for r in rows('depth.csv') if int(r['b'])==b and r['order']=='lag' and r['arm']=='static']
        print('lag N=64 B=',b,'2048/2048 2048/512 512/512 cycles',*[r['cycles'] for r in d])

if __name__=='__main__':
    if sys.argv[1:] == ['generate']: generate()
    elif sys.argv[1:] == ['analyze']: analyze()
    else: raise ValueError('use generate or analyze')
