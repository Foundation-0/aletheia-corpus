from metrics47 import *
from collections import defaultdict
def describe(tables):
    cues=defaultdict(Counter);cats=defaultdict(Counter);examples={}
    for row in tables['PREDICTIONS']:
        if row['split']=='id':continue
        group=row['model'],row['split'],row['kind']
        key=group+(row['frame'],row['cue'])
        act=row['action'];gold=row['label']
        for c in [cues[key],cats[group]]:
            c.update(dict(n=1,correct=int(act==gold),write=int(act==0),veto=int(act==1),delete=int(act==2)))
        if act!=gold and (key not in examples or len(examples[key]['clause'])>len(row['clause'])):examples[key]=row
    ex=[]
    for (m,s,k,j,z),v in cues.items():
        r=examples.get((m,s,k,j,z))
        ex.append(dict(model=m,split=s,kind=k,frame=j,cue=z,**v,example=r['clause'] if r else '',predicted=['ASSERT','NON_ASSERT','RETRACT'][r['action']] if r else '',seed=r['seed'] if r else ''))
    groups=defaultdict(Counter)
    for r in tables['PAIRS']:
        for bank in ['both',str(1+r['group']//96)]:
            groups[r['model'],bank,r['method']].update(dict(octets=1,**{k:r[k] for k in ('exact','plain_non','contrast_non','delete_update','correct')}))
    return dict(CATEGORIES=[dict(model=m,split=s,kind=k,**c) for (m,s,k),c in cats.items()],CUES=ex,
                MATCHED=[dict(model=m,bank=b,method=k,**v) for (m,b,k),v in groups.items()])
def readout(tables):
    data=obj('raw/readout.json');by=defaultdict(Counter)
    gold={(r['seed'],r['length'],r['trial'],r['condition']):r for r in tables['E2E_OUTPUTS'] if r['method']=='GATE'}
    seen=set()
    for r in data:
        key=r['seed'],r['length'],r['trial'],r['condition']
        g=gold[key]
        check((r['pin'],r['target'],r['hops'])==(g['pin'],g['target'],g['hops']) and r['target'] and int(r['greedy'].lstrip().startswith(r['target']))==r['hit'],'LM readout')
        check((r['method'],key) not in seen,'duplicate read')
        seen.add((r['method'],key))
        for subset in ['all']+(['paired'] if key[0]==SEEDS[0] and key[2] in (1,3) and key[3] in ('clean','poison') and key[1]<=65536 else []):
            by[r['method'],subset,r['length'],r['condition']].update(dict(n=1,hits=r['hit'],graph_hits=g['correct']))
    check(Counter(m for m,k in seen)=={'WINDOW':1152,'FULL':8},'LM counts')
    return dict(LM_READS=[dict(mode=m,subset=u,tokens=t,condition=b,**v) for (m,u,t,b),v in sorted(by.items())])
