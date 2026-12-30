"""Reduction shared by the writer and read-only portable verification."""
from collections import Counter
import csv
import io
import json
from statistics import mean

import evidence
from evidence import (check,SEEDS,TRAIN,DEPLOY,ARMS,BATCHES,LENGTHS,MODES)
import prose
import replay
import repair


def serialize(obj):
    return (json.dumps(obj,allow_nan=False,indent=2,sort_keys=True)+'\n').encode()


def csvdata(rows):
    out=io.StringIO()
    keys=dict.fromkeys(k for row in rows for k in row)
    w=csv.DictWriter(out,fieldnames=list(keys),lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    return out.getvalue().encode()


def train_rows(task,data,met):
    records=[]
    arms=data['arms'] if task!='router' else data['arms']['C']['routers']
    for arm,r in arms.items():
        m=met[arm]
        n=len(r['losses'])
        records.append(dict(task=task,seed=data['seed'],arm=arm,steps=n,params=r['params'],
                            ms_step=1000*m['seconds']/n,peak_mib=r['peak']/2**20,
                            tok_s=m['tokens']/m['seconds'],last_loss=r['losses'][-1],
                            digest=r['final'],**m))
    return records


def failures(n):
    # Disjoint ordered attribution based on actual commit records.
    rows=[]
    for cell in n['cells']:
        categories=Counter()
        for r in cell['rows']:
            y=r['target']
            events=r['events']['both']
            gold=r['gold']
            expected={(s,rs[0]):(i,v) for i,s,rs,v in gold[:-1]}
            _,x,chain,_=gold[-1]
            if bytes.fromhex(r['out']['both']).startswith(y.encode()):
                category='correct'
            elif gold[-1] not in events:
                category='query'
            elif r['stale'] and r['copy']['both']==r['stale']:
                category='stale'
            else:
                category='other'
                for j,rel in enumerate(chain):
                    pos,v=expected[x,rel]
                    if [pos,x,[rel],v] not in events:
                        category='missing_edge_'+str(j+1)
                        break
                    x=v
            categories[category]+=1
        fields=['correct','query','stale','missing_edge_1','missing_edge_2','missing_edge_3','other']
        rows.append(dict(seed=n['seed'],T=cell['t'],suite=cell['suite'],**{k:categories[k] for k in fields}))
    return rows


def collect():
    p,raw=evidence.plan_and_text()
    pool=prose.pool(raw)
    names=['WORKERS','TRAIN','PARITY','WIKITEXT','PHASE','NL_RETRIEVAL','ABLATIONS',
           'CAUSAL','CORRECTED','FAILURES','DECODE','ONLINE']
    tables={name:[] for name in names}
    for seed in SEEDS:
        data={}
        meters={}
        for k in 'WJEND':
            data[k],meters[k],record=evidence.worker(k+str(seed))
            tables['WORKERS'].append(record)
        w,j,e,n,d=[data[k] for k in 'WJEND']
        if seed!=24017:
            x,_,record=evidence.worker('X'+str(seed))
            tables['WORKERS'].append(record)
            check(x['sources']==n['sources'],'identical models for corrections')
            for cell in n['cells']:
                length,s=cell['t'],cell['suite']
                i=repair.AFFECTED.get((seed,length,s))
                if i is not None:
                    old=cell['rows'][i]
                    new=x['patch'][f'{length}/{s}/{i}']
                    for k in replay.VARIANTS:
                        target=old['target']
                        tables['CORRECTED'].append(dict(seed=seed,T=length,suite=s,index=i,arm=k,
                            target=target,original_offset=old['offset'],fixed_offset=new['offset'],
                            original_hit=int(bytes.fromhex(old['out'][k]).startswith(target.encode())),
                            fixed_hit=int(bytes.fromhex(new['out'][k]).startswith(target.encode()))))
            repair.merge(n,x['patch'])
        windows=evidence.inputs(w,j,p,raw)
        tables['PARITY'].append(evidence.paired(w,j))
        tables['TRAIN']+=train_rows('wiki',w,meters['W'])
        tables['TRAIN']+=train_rows('joint',j,meters['J'])
        tables['TRAIN']+=train_rows('router',j,meters['J'])
        wiki,ph=replay.evaluation(e,j,windows)
        tables['WIKITEXT'].append(wiki)
        tables['PHASE'].append(ph)
        nl,abl,cuts,service=replay.language(n,j,pool)
        tables['NL_RETRIEVAL']+=nl
        tables['ABLATIONS']+=abl
        tables['CAUSAL']+=cuts
        tables['FAILURES']+=failures(n)
        tables['DECODE']+=replay.serving(d,j,meters['D'],service)
        tables['ONLINE'].append(dict(seed=seed,**d['checks']))
    workers=sorted(tables['WORKERS'],key=lambda r:r['started'])
    check(all(a['ended']<b['started'] for a,b in zip(workers,workers[1:])),'overlap')
    tables['DECODE_POOLED']=pooled_serving(tables['DECODE'])
    tables['NL_POOLED']=pooled_language(tables)
    return tables


def pooled_serving(rows):
    out=[]
    for b in BATCHES:
        for k in ARMS:
            a=[r for r in rows if r['batch']==b and r['arm']==k]
            check(len(a)==3,'seed count')
            if any(r['oom'] for r in a):
                continue
            n=sum(r['tokens'] for r in a)
            t=sum(r['seconds'] for r in a)
            j=sum(r['joules'] for r in a)
            out.append(dict(batch=b,arm=k,tok_s=n/t,peak_mib=mean(r['peak_mib'] for r in a),
                            energy_tok_per_j=n/j,energy_j_per_tok=j/n,nvml_avg_power_w=j/t,
                            energy_wh_run=j/3600,tokens=n,seconds=t,joules=j))
    return out


def pooled_language(t):
    out=[]
    items=t['NL_RETRIEVAL']+[r for r in t['ABLATIONS'] if r['arm'] in MODES[1:]]
    for length,d in LENGTHS:
        for s in prose.SUITES:
            for arm in ['A','C',DEPLOY,'shuffle','first','bare','equilibrium']:
                group=[r for r in items if (r['T'],r['suite'],r['arm'])==(length,s,arm)]
                check([r['seed'] for r in group]==SEEDS,'nl seeds')
                counts={k:sum(r[k] for r in group) for k in ('correct','total','both_correct','pairs',
                                                               'stale','hits','exact_span','base','counterfactual')}
                check(counts['total']==768 and counts['pairs']==384,'paired count')
                out.append(dict(T=length,distance=d,suite=s,arm=arm,**counts,
                                accuracy=counts['correct']/768,stale_rate=counts['stale']/768 if s=='overwrite' else ''))
    return out


def g1(a,c,parity):
    return (c['ms_step']<a['ms_step'] and c['peak_mib']<a['peak_mib'] and
            c['energy_tok_per_j']>a['energy_tok_per_j'] and parity['max_abs_loss']==0 and parity['final_identical'])


def g2(counts):
    return (100*counts[DEPLOY]>=85*768 and 100*counts['shuffle']<=10*768 and
            all(100*(counts[DEPLOY]-counts[k])>=60*768 for k in ['A','C','shuffle']))


def g3(w,p):
    return (w[DEPLOY]<w['A'] and w[DEPLOY]<=w['C']+.005 and
            (p[DEPLOY]-max(p['A'],p['R']))*100>=10*256)


def g4(a,c):
    return (not a['oom'] and not c['oom'] and c['tok_s']>a['tok_s'] and
            c['peak_mib']<a['peak_mib'] and c['energy_tok_per_j']>a['energy_tok_per_j'])


def g5(aug,first,stale):
    return 100*aug>=85*768 and 100*first<=15*768 and 100*stale>=85*768


def ratios(a,g):
    return dict(speed=g['tok_s']/a['tok_s'],memory=a['peak_mib']/g['peak_mib'],
                efficiency=g['energy_tok_per_j']/a['energy_tok_per_j'])


def verdict(t,verified):
    train=[]
    quality=[]
    for i,seed in enumerate(SEEDS):
        models={r['arm']:r for r in t['TRAIN'] if r['seed']==seed and r['task']=='wiki'}
        train.append(g1(models['A'],models['C-selckpt'],t['PARITY'][i]))
        quality.append(g3(t['WIKITEXT'][i],t['PHASE'][i]))
    language={}
    control={}
    for length,_ in LENGTHS:
        for s in prose.SUITES:
            cell={r['arm']:r for r in t['NL_POOLED'] if r['T']==length and r['suite']==s}
            language[f'{length}/{s}']=g2({k:v['correct'] for k,v in cell.items()})
            if s=='overwrite':
                control[str(length)]=g5(cell[DEPLOY]['correct'],cell['first']['correct'],cell['first']['stale'])
    causal=len(t['CAUSAL'])==192 and all(r['exact'] for r in t['CAUSAL'])
    wins={}
    speed={}
    for b in BATCHES:
        wins[str(b)]=[]
        speed[str(b)]={}
        for seed in SEEDS+['pooled']:
            table='DECODE_POOLED' if seed=='pooled' else 'DECODE'
            cell={r['arm']:r for r in t[table] if r.get('seed','pooled')==seed and r['batch']==b}
            if seed!='pooled':
                wins[str(b)].append(g4(cell['A'],cell[DEPLOY]))
            if all(k in cell and not cell[k].get('oom') for k in ['A',DEPLOY]):
                speed[str(b)][str(seed)]=ratios(cell['A'],cell[DEPLOY])
    suffix=next((b for b in BATCHES if all(all(wins[str(j)]) for j in BATCHES if j>=b)),None)
    online=all(not r['mismatches'] for r in t['ONLINE']) and all(not r.get('initial_copy_mismatch') for r in t['DECODE'])
    gates=dict(G1=all(train),G2=causal and all(language.values()),G3=all(quality),
               G4=online and suffix is not None and suffix<=8,
               G5=len(t['ABLATIONS'])==96 and all(control.values()),G6=verified)
    return dict(gates=gates,all_pass=all(gates.values()),seeds=SEEDS,G1_by_seed=train,G2_by_cell=language,
                causality=causal,G3_by_seed=quality,G4_by_batch_seed=wins,online_equivalence=online,
                crossover_batch=suffix,ratios=speed,G5_by_length=control,seal=evidence.SEAL)
