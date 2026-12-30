"""CPU-only reduction. GPU observations are never rounded before decisions."""
import csv
import hashlib
import json
import math
from pathlib import Path

import numpy as np


def read(file):
    return json.loads(Path(file).read_text())


def write(file,obj):
    Path(file).write_text(json.dumps(obj,allow_nan=False,indent=2,sort_keys=True)+'\n')


def table(file,rows):
    with open(file,'w',newline='') as stream:
        out=csv.DictWriter(stream,fieldnames=list(rows[0]))
        out.writeheader()
        out.writerows(rows)


def mean(xs):
    return math.fsum(xs)/len(xs)


def numerical():
    # Sequential scalar implementation in Python complex arithmetic.
    cases=read('NUM.json')['cases']
    with np.load('scan_arrays.npz') as arr:
        for i,row in enumerate(cases):
            t=row['t']
            ds=row['delays']
            rng=np.random.default_rng(210000+100*t+ds[0])
            v=rng.uniform(-.2,.2,(4,t,2)).astype('f')
            radius=rng.uniform(.05,.999,(4,t))
            angle=rng.uniform(-np.pi,np.pi,(4,t))
            radius[3]=.999
            angle[3]=np.pi/16
            w=(radius[:,:,None]*np.stack([np.cos(angle),np.sin(angle)],2)).astype('f')
            g=rng.uniform(-1,1,(4,t,2)).astype('f')
            ref=np.zeros((3,4,t,2))
            for j in range(4):
                delay=ds[j//2]
                for c in (range(2) if row['real'] else [None]):
                    def values(a):
                        return [float(u[c]) if c is not None else complex(*u) for u in a[j]]
                    vs,ws,gs=map(values,(v,w,g))
                    ring=[0]*delay
                    z=[]
                    for k in range(t):
                        slot=k%delay
                        ring[slot]=vs[k]+ws[k]*ring[slot]
                        z.append(ring[slot])
                    dv=gs.copy()
                    for k in reversed(range(t-delay)):
                        dv[k]+=ws[k+delay].conjugate()*dv[k+delay]
                    dw=[0]*delay+[dv[k]*z[k-delay].conjugate() for k in range(delay,t)]
                    if c is None:
                        a=np.array([z,dv,dw])
                        ref[:,j,:,0]=a.real
                        ref[:,j,:,1]=a.imag
                    else:
                        ref[:,j,:,c]=[z,dv,dw]
            got=arr['out'+str(i)]
            rel=np.max(abs(got-ref),axis=2)/np.maximum(np.max(abs(ref),axis=2),1e-30)
            row.update(cpu_rel=rel.tolist(),cpu_ring_abs=float(abs(got[0]-ref[0]).max()))
    write('CPU_REPLAY.json',cases)
    base=[r for r in cases if 'dense_rel' in r]
    peaks={k:np.array([r[k] for r in base]).max((0,2)).tolist() for k in ['dense_rel','cpu_rel']}
    peaks.update({k:max(r[k] for r in base) for k in ['ring_abs','cpu_ring_abs']})
    return peaks


def resolve(name):
    files=[f for f in Path('.').glob(name+'.*.run.json') if read(f)['state']=='ok'
           and read(f)['result']==hashlib.sha256(Path(name+'.json').read_bytes()).hexdigest()]
    if len(files)!=1:
        raise RuntimeError(name)
    return read(files[0])


def board_data(meta):
    tag=meta['tag']
    raw=read(tag+'.power.json')
    trace=raw['trace']
    seconds=(trace[-1][0]-trace[0][0])*1e-9
    joules=sum((b[0]-a[0])*(a[1]+b[1]) for a,b in zip(trace,trace[1:]))/2e12
    end,rc,mib=map(int,Path(tag+'.post_mib').read_text().split())
    if rc or end<meta['ended']:
        raise RuntimeError(tag)
    return dict(seconds=seconds,joules=joules,nvml_avg_power_w=joules/seconds,
                energy_wh_run=joules/3600,peak_nvml_bytes=max(x[2] for x in trace),
                cleanup_bytes=meta['cleanup_bytes'],post_mib=mib,raw=tag+'.power.json',
                meters={key:{k:v for k,v in m.items() if k!='intervals'} for key,m in raw['meters'].items()})


def reduce_rows(p,nv):
    wiki=[]
    dec=[]
    joint=[]
    for name in ['WIKI','JOINT']:
        for r in read(name+'.json'):
            key=r['key']
            base={k:r[k] for k in ['key','arm','seed','params','initial','embedding','final']}
            base['batches']=hashlib.sha256(''.join(v for k,v in sorted(r['data'].items())).encode()).hexdigest()
            train=nv[name]['meters'][key]
            steps=len(r['losses'])
            time=dict(steps=steps,ms_step=1000*train['seconds']/steps,**train)
            if name=='WIKI':
                wiki.append(dict(**base,T=r['t'],valid_nll=mean(r['valid']),test_nll=mean(r['test']),**time))
                if 'decode' in r:
                    m=nv[name]['meters'][key+'/decode']
                    d=r['decode']
                    diff=max(abs(u-v) for u,v in zip(d['first'],d['parallel']))
                    dec.append(dict(key=key+'/decode',arm=r['arm'],seed=r['seed'],T=r['t'],
                                    cache_bytes=sum(d['cache_bytes']),first_max_abs=diff,
                                    ms_byte=1000*m['seconds']/m['tokens'],**m))
            else:
                greedy=np.frombuffer(bytes.fromhex(r['greedy']),np.uint8).reshape(256,511)
                phase=np.repeat(np.arange(32),8)[:,None]
                speed=np.tile(np.arange(1,16,2),32)[:,None]
                targets=(phase+speed*np.arange(1,513))%32
                for k,v in r['scores'].items():
                    t=int(k)
                    tf=np.frombuffer(bytes.fromhex(v['teacher']),np.uint8).reshape(256,t)
                    hits=int((targets[:,1:t]==tf[:,1:]).sum())
                    exact=int((targets[:,1:t]==greedy[:,:t-1]).all(1).sum())
                    joint.append(dict(**base,T=t,valid_nll=mean(v['valid']),test_nll=mean(v['test']),
                                      osc_nll=mean(v['osc']),tf_hits=hits,tf_total=256*(t-1),
                                      greedy_exact=exact,greedy_total=256,**time))
    table('E_WIKI.csv',wiki)
    table('E_OSC.csv',joint)
    table('DECODE.csv',dec)
    return wiki,dec,joint


def race(p,wiki,dec):
    ret={}
    for arm in p['arms'][1:]:
        by={}
        for key,rows in [('test_nll',wiki),('ms_step',wiki),('train_tok_J',wiki),('ms_byte',dec),('decode_tok_J',dec)]:
            more=key.endswith('_J')
            values={(r['T'],r['seed'],r['arm']):r['energy_tok_per_j' if more else key] for r in rows}
            margins={}
            for t in sorted({r['T'] for r in rows}):
                margins[t]=[(values[t,s,arm]-values[t,s,p['arms'][0]])*(1 if more else -1) for s in p['seeds']]
            wins=sum(x>0 for m in margins.values() for x in m)
            ts=next((t for t in margins if all(min(m)>0 for k,m in margins.items() if k>=t)),None)
            by[key]=dict(wins=wins,total=3*len(margins),T_star=ts,passed=wins==3*len(margins),margins=margins)
        both=next((t for t in [512,1024] if all(v['T_star'] is not None and v['T_star']<=t for v in by.values())),None)
        ret[arm]=dict(metrics=by,T_star=both)
    return ret


def main():
    plan=read('PREREGISTRATION.json')
    peaks=numerical()
    runs={name:resolve(name) for name in ['NUM','WIKI','JOINT']}
    nv={k:board_data(v) for k,v in runs.items()}
    write('NVML.json',nv)
    wiki,dec,joint=reduce_rows(plan,nv)
    stats={k:v for r in runs.values() for k,v in r['compiled'].items()}
    err=[peaks[k] for k in ['dense_rel','cpu_rel']]
    gates={'A.forward':max(x for a in err for x in a[0])<1e-5,
           'A.vjp':max(x for a in err for pair in a[1:] for x in pair)<1e-4,
           'A.ring':max(peaks['ring_abs'],peaks['cpu_ring_abs'])<1e-5,
           'A.resources':all(x['warps']==1 and x['spills']==x['shared']==0 for x in stats.values())
                 and all(len(c['kernels'])==2 for c in read('NUM.json')['cases'])}
    paired=len(wiki)==60 and len(dec)==24 and len(joint)==48
    for group,task in [(wiki,'wiki'),(joint,'joint')]:
        paired &= all(r['params']==plan['params_per_arm'][task] for r in group)
        for s in plan['seeds']:
            for t in sorted({r['T'] for r in group}):
                cells=[r for r in group if r['seed']==s and r['T']==t]
                paired &= len({r['arm'] for r in cells})==4
                paired &= all(len({r[k] for r in cells})==1 for k in ['embedding','initial','batches'])
    gates['B.match']=paired and all(m['cleanup_bytes']==0 and m['post_mib']<50 and
                       all(v['joules']>0 and v['samples']>=2 for v in m['meters'].values()) for m in nv.values())
    comparisons=race(plan,wiki,dec)
    for v in comparisons.values():
        v['dominance']=all(gates.values()) and all(q['passed'] for q in v['metrics'].values())
    osc={arm:all(r['greedy_exact']==256 for r in joint if r['arm']==arm) for arm in plan['arms']}
    gates['B.osc_unique']=osc[plan['arms'][2]] and all(r['greedy_exact']<256 for r in joint
                                                     if r['arm'] in plan['arms'][:2] and r['T']==512)
    # The audit is a separate receipt so the verifier never self-certifies.
    write('VERDICTS.json',dict(preregistration=hashlib.sha256(Path('PREREGISTRATION.json').read_bytes()).hexdigest(),
          gates=gates,numerical=peaks,race=comparisons,osc_exact=osc,compiled=len(stats)))


if __name__=='__main__':
    main()
