"""Derive held-out results from the locked score files in the standard library."""
from calibration54 import *
from fixtures48 import *
from ledger48 import event,pack,Ledger,decode
from statistics import mean
def validated(p):
    check(len(p)==5 and all(type(v)==int for v in p) and 0<=p[1]<=255 and 0<=p[3]<2**32,'record format')
    x,rs,y,s,g=event(p)
    check(g in range(3) and math.isfinite(s) and len(x)<=7 and len(y)<=7 and
          all(r in range(3) for r in rs) and ((not x and not rs and not y) or (x and (len(rs)==1 if y else 1<=len(rs)<=4))),'record syntax')
    return x,rs,y,s,g
@lru_cache(None)
def read_bank(m,seed):
    name=root(m,seed)
    lengths=obj(name+'.lengths.json');ss=textbank(m,seed)
    check(set(lengths)==set(ss) and min(lengths.values())>=1 and max(lengths.values())<=256,'corpus')
    raw_ev={s:list(z) for s,z in zip(ss,struct.iter_unpack('<5q',Path(name+'.events').read_bytes()),strict=True)}
    return lengths,raw_ev,{s:validated(z) for s,z in raw_ev.items()}
def verify_prompt(p,n):
    check(len(p)==n and all(math.isfinite(u) and u<=0 for u in p) and abs(sum(map(math.exp,p))-1)<1.e-9,'prompt probabilities')
def provenance(s):
    check(len(s)==5 and all(isinstance(i,int) and i>=0 for i in s) and s[-1]<2**32 and math.isfinite(bits(s[-1])),'candidate')
    validated(s[:4]+[1])
def check_rows(d,n):
    check(len(d['prompts'])==n and len(d['stage'])>=n,'samples')
    for pr,(_,linear,mlp) in zip(d['prompts'],d['stage'][:n],strict=True):
        check(len(linear)==len(mlp)==len(pr)==3 and all(math.isfinite(x) for x in linear+mlp),'head')
        for v,k in zip(pr,[3,2,2]):verify_prompt(v,k)
def summarize(rows,logits,pred,ops):
    k=kinds_of(rows);y=[LABEL[i] for i in k];c=Counter(zip(k,pred));matrix=Counter(zip(y,pred))
    area,ap=ranking(y,[a-max(n,r) for a,n,r in logits])
    mask=[p for p,e,g in zip(pred,ops,y,strict=True) if g==1 and e[2]]
    return dict(n=len(k),auc=area,ap=ap,plain=c[0,0],np=k.count(0),contrast=c[1,0],nc=k.count(1),
        update=c[7,0],nu=k.count(7),negative=y.count(1),fp=matrix[1,0],non_delete=matrix[1,2],
        proposed=len(mask),cond_fp=mask.count(0),r_tp=c[6,2],r_pred=pred.count(2),nr=y.count(2),
        delete_plain=c[0,2],delete_update=c[7,2],correct=sum(i==j for i,j in zip(y,pred)),
        octets=sum(pred[j:j+8]==LABEL for j in range(0,len(k),8)) if rows[0][3]>=0 else 0)
def rates(d):
    return dict(plain_recall=ratio(d['plain'],d['np']),contrast_recall=ratio(d['contrast'],d['nc']),
        fpr=ratio(d['fp'],d['negative']),conditional=ratio(d['cond_fp'],d['proposed']),
        recall=ratio(d['r_tp'],d['nr']),precision=ratio(d['r_tp'],d['r_pred']),f1=ratio(2*d['r_tp'],d['nr']+d['r_pred']))
def ablations():
    lock=obj('LOCK.json')
    cells=[];predictions=[];pooled=[];by=defaultdict(Counter)
    for seed in SEEDS:
        rows=list(samples(seed,'ood'))
        check(len(rows)==2448,'OOD size')
        for i in range(912,len(rows),8):
            octet_rows=rows[i:i+8]
            check(kinds_of(octet_rows)==list(range(8)) and len({r[3:7] for r in octet_rows})==1,'matched inputs')
        shared=None
        for m in MODELS:
            key=m+str(seed);d=obj(root(m,seed)+'.ood.json')
            check(d['pin']==sha('\n'.join(r[-1] for r in rows).encode()) and len(d['lens'])==len(d['stage'])==len(rows),'clause identity')
            check_rows(d,len(rows))
            ptr=[p for p,l,u in d['stage']]
            for p in ptr:provenance(p)
            if shared is None:shared=(ptr,d['lens'])
            check(shared==(ptr,d['lens']),'same proposal')
            ops=[operand(p,lock['threshold']) for p in ptr]
            outputs={}
            for a in ARMS:
                w=lock['choices'][key][a]['w']
                values=[dispatch(a,p,l,u,w) for p,(_,l,u) in zip(d['prompts'],d['stage'],strict=True)]
                outputs[a]=([v[0] for v in values],[v[1] for v in values])
            for a,z in controls([r for r in samples(seed,'train') if permitted(r[-1])],rows,d['lens']).items():
                outputs[a]=([max(range(3),key=u.__getitem__) for u in z],z)
            for a in [THREEWAY,CTRL]:
                z=outputs[a][1] if a==CTRL else [p[0] for p in d['prompts']]
                outputs[a+'-uncal']=([max(range(3),key=u.__getitem__) for u in z],z)
            for part,section in [('ood',slice(912)),('matched',slice(912,None))]:
                for arm,(p,z) in outputs.items():
                    c=summarize(rows[section],z[section],p[section],ops[section])
                    fields=list(c)
                    cells.append(dict(model=m,seed=seed,bank=part,arm=arm,**c,**rates(c)))
                    if arm not in ARMS:continue
                    for r,a in zip(rows[section],p[section],strict=True):
                        kind,cue,j=r[:3]
                        by[m,part,arm,kind,cue,j].update(n=1,A=a==0,N=a==1,R=a==2,correct=a==LABEL[KINDS.index(kind)])
            for i,(kind,cue,j,group,x,r,y,s) in enumerate(rows):
                px,rs,py,*_=event(ops[i]+[1])
                predictions.append(dict(model=m,seed=seed,bank='ood' if i<912 else 'matched',frame=j,kind=kind,cue=cue,group=group,
                    x=x,r=r,y=y,px=px,pr=''.join(map(str,rs)),py=py,exact=int((px,rs,py)==(x,[r],y)),
                    **{a:'ANR'[outputs[a][0][i]] for a in ARMS}))
    for m,bank,arm in sorted({(r['model'],r['bank'],r['arm']) for r in cells}):
        group=[c for c in cells if (c['model'],c['bank'],c['arm'])==(m,bank,arm)]
        check(len(group)==3,'seed coverage')
        data={f:(mean if f in ('auc','ap') else sum)(c[f] for c in group) for f in fields}
        pooled.append(dict(model=m,bank=bank,arm=arm,**data,**rates(data)))
    return dict(METRICS=cells,POOLED=pooled,PREDICTIONS=predictions,
        CUES=[dict(model=m,bank=b,arm=a,kind=k,cue=c,frame=j,**v) for (m,b,a,k,c,j),v in sorted(by.items())])
def verify_sparse(seed):
    lock=obj('LOCK.json');m='instruct';arm=lock['arm'];params=lock['choices'][m+str(seed)][arm]['w']
    base=root(m,seed)
    lengths,raw_ev,lookup=read_bank(m,seed)
    scores=iter(load(base+'.scores.gz'));n=0
    for j,(s,(candidate,lin,mlp)) in enumerate(zip(textbank(m,seed),load(base+'.stage.gz'),strict=True)):
        provenance(candidate)
        op=operand(candidate,lock['threshold']);pred=1
        if op[2]:
            i,pr,z=next(scores);n+=1
            check(i==j,'proposal index')
            for v,k in zip(pr,[3,2,2],strict=True):
                if (arm==ORTHO)==(k==2):verify_prompt(v,k)
                else:check(v is None,'unused prompt')
            pred,value=dispatch(arm,pr,lin,mlp,params)
            check(value==z,'score replay')
        check(op+[pred]==raw_ev[s],'event replay')
    check(next(scores,None) is None,'extra scores')
    return n
def extraction():
    from audit54 import random_order
    lock=obj('LOCK.json');ct=defaultdict(Counter);sparse=[];unique=set()
    for seed in SEEDS:
        def assess(key,op,target):
            x,rs,y,*_=event(op+[1])
            stats=dict(n=1,proposed=int(bool(y)),exact=int((x,rs,y)==target if target else not y),
                reversed=int(bool(target) and (y,rs,x)==target),null=int(not y),read=int(bool(x and not y)))
            for i in [0,seed]:ct[i,key].update(**stats)
        base=root('instruct',seed);z=obj(base+'.ood.json')
        for i,r in enumerate(samples(seed,'ood')):
            kind,cue,j,group,x,rid,y,s=r
            key=kind if i<912 else 'matched_'+kind
            assess(key,operand(z['stage'][i][0],lock['threshold']),(x,[rid],y))
        lens,ev,lookup=read_bank('instruct',seed);n=verify_sparse(seed)
        bg=prose_list()
        check(len(bg)==len(set(bg))==6004,'background')
        for s in bg:
            assess('prose',ev[s][:4],None)
            if ev[s][2]:unique.add(s)
        sparse.append(dict(seed=seed,distinct=len(ev),prompts=n,prose=len(bg),prose_prompts=sum(bool(ev[s][2]) for s in bg)))
        for tr in cases(seed):
            for j,s in zip([0]+random_order(tr),tr['base'],strict=True):
                a,r,b=tr['facts'][j]
                for key in ['grid_all','grid_first4' if tr['t']<=262144 else 'grid_512']:
                    assess(key,ev[s][:4],(a,[r],b))
    return dict(EXTRACTOR=[dict(seed=s,kind=k,**v,distinct_prose_fp=len(unique) if not s and k=='prose' else '') for (s,k),v in sorted(ct.items())],SPARSE=sparse)
