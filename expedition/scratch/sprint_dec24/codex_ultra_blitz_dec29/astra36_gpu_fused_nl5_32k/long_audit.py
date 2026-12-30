"""Exact FIFO counterfactuals. Preserve wrong or missing detector outputs."""
from collections import Counter
from decimal import Decimal as D
from statistics import median
from types import SimpleNamespace
import hashlib
import design
import prose
from design import generate,names,split,TASKS,LONG,PAIRS,SEEDS
from auditlib import bind_target,packed,check,replay,sha,DiscreteRandom

design.random=SimpleNamespace(Random=DiscreteRandom)
HEADS={'base':'nl5','cal':'lf','prose':'cal'}

def score(ev,raw,meta,out):
    gold=meta['gold']
    positions={j for j,*_ in gold[:-1]}
    t=len(raw)
    y=meta['target']
    unlimited={}
    fifo={}
    limited={}
    evictions=filler=missing=0
    last=-1
    for j,x,r,dest in ev:
        check(last<j<t and raw[j] in b'.!?\n' and 1<=len(x)<=7 and x.isalpha() and
              1<=len(r)<=4 and set(r)<={0,1,2},'long event')
        last=j
        if dest:
            check(len(r)==1 and len(dest)<=7 and dest.isalpha(),'write shape')
            key=x,r[0]
            unlimited[key]=dest
            filler+=int(j not in positions and j!=t-1)
            if j in positions or j==t-1:
                limited[key]=dest
            if key not in fifo and len(fifo)==32:
                del fifo[next(iter(fifo))]
                evictions+=1
            fifo[key]=dest
    def answer(table):
        if not ev or ev[-1][0]!=t-1 or ev[-1][-1]:
            return ''
        node=ev[-1][1]
        for rel in ev[-1][2]:
            node=table.get((node,rel),'')
        return node
    got=answer(fifo)
    check(got==replay(ev).get(t-1,'') and bytes.fromhex(out['4']).startswith(got.encode()),'long replay')
    stock=replay([e for e in ev if len(e[2])<=3]).get(t-1,'')
    check(bytes.fromhex(out['3']).startswith(stock.encode()),'stock replay')
    hit=bytes.fromhex(out['4']).startswith(y.encode())
    stock_hit=bytes.fromhex(out['3']).startswith(y.encode())
    rescued=not hit and answer(unlimited)==y and answer(limited)==y
    return Counter(total=1,hits=int(hit),stock=int(stock_hit),filler=filler,evictions=evictions,
                evicted_prompts=int(evictions>0),fifo_fail=int(rescued),no_filler=int(answer(limited)==y),
                exact_facts=sum(e in ev for e in gold[:-1]),queries=int(gold[-1] in ev))

def reduce_long(plan,tables,heads=HEADS,expected=None):
    pool=prose.pool(split(plan,'test'))
    vocab=names(plan)
    groups={(t,k,m):Counter() for t in LONG for k in TASKS for m in heads.values()}
    h=hashlib.sha256()
    for seed in SEEDS:
        data={k:packed(k+str(seed)) for k in ['a','c',*heads]}
        for mode,d in data.items():
            core=plan['cores'][('A' if mode=='a' else 'C')+str(seed)]['final']
            check(seed==d['seed'] and d['vocab']==vocab and d['core']==core,'source')
            check(len(d['cells'])==(0 if mode=='c' else 12),'long matrix')
            if expected:
                check(d['router']==expected[seed].get(heads.get(mode)),'long weights')
            for t in LONG:
                timing=d['timing'][str(t)]
                check(len(timing['ns'])==5 and min(timing['ns'])>0 and 0<timing['peak']<6656*2**20,'timing')
                tables['LONG_TIMING'].append(dict(seed=seed,T=t,arm=heads.get(mode,mode.upper()),
                    B=1,median_ns=median(timing['ns']),peak=timing['peak']))
        for i,(t,k) in enumerate((t,k) for t in LONG for k in TASKS):
            cells={m:d['cells'][i] for m,d in data.items() if m!='c'}
            check(all((c['t'],c['suite'],len(c['rows']))==(t,k,PAIRS*2)
                      and c['ns']>0 and 0<c['peak']<6656*2**20 for c in cells.values()),'long cell')
            local={m:Counter() for m in heads}
            for j,(raw,meta) in enumerate(generate(seed,t,k,pool,vocab)):
                h.update(raw)
                bind_target(meta["gold"],t,meta["target"])
                if j%2:
                    edits=[p for p,(a,b) in enumerate(zip(before,raw)) if a!=b]
                    check(bool(edits) and max(edits)-min(edits)<7 and meta['target']!=original,'paired edit')
                else:
                    before,original=raw,meta['target']
                rows={m:c['rows'][j] for m,c in cells.items()}
                check(all(r['pin']==meta['pin'] and len(bytes.fromhex(r['dense']))==7 for r in rows.values()),'long prompt')
                for mode in heads:
                    r=rows[mode]
                    result=score(r['ev'],raw,meta,r)
                    result.update(A=int(bytes.fromhex(rows['a']['dense']).startswith(meta['target'].encode())),
                                  C=int(bytes.fromhex(r['dense']).startswith(meta['target'].encode())))
                    if mode=='base':
                        baseline=result
                    else:
                        result.update(gained=int(result['hits']>baseline['hits']),
                                      lost=int(result['hits']<baseline['hits']),
                                      fifo_recovered=baseline['fifo_fail']*result['hits'])
                    local[mode].update(result)
            for mode,m in heads.items():
                groups[t,k,m].update(local[mode])
                tables['LONG_SEEDS'].append(dict(seed=seed,T=t,task=k,arm=m,ns=cells[mode]['ns'],
                   peak=cells[mode]['peak'],**local[mode]))
    for (t,k,m),c in groups.items():
        tables['LONG'].append(dict(T=t,task=k,arm=m,**c))
    return h.hexdigest()
