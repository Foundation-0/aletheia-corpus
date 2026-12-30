"""Derive held-out results from the locked score files in the standard library."""
from lock52 import *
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
def counts(rows,ad,t,events):
    k=kinds_of(rows);y=[LABEL[i] for i in k]
    pred=[choose(u,t) for u in ad]
    auc,ap=ranking(y,[a for a,d in ad])
    c=Counter(zip(k,pred));matrix=Counter(zip(y,pred))
    mask=[p for p,e,g in zip(pred,events,y,strict=True) if g==1 and e[2]]
    return dict(n=len(k),auc=auc,ap=ap,plain=c[0,0],np=k.count(0),contrast=c[1,0],nc=k.count(1),
        update=c[7,0],nu=k.count(7),negative=y.count(1),fp=matrix[1,0],non_delete=matrix[1,2],
        proposed=len(mask),cond_fp=mask.count(0),r_tp=c[6,2],r_pred=pred.count(2),nr=y.count(2),
        delete_plain=c[0,2],delete_update=c[7,2],correct=sum(i==j for i,j in zip(y,pred)),
        octets=sum(pred[j:j+8]==LABEL for j in range(0,len(k),8)) if rows[0][3]>=0 else 0)
def rates(d):
    return dict(plain_recall=ratio(d['plain'],d['np']),contrast_recall=ratio(d['contrast'],d['nc']),
                fpr=ratio(d['fp'],d['negative']),conditional=ratio(d['cond_fp'],d['proposed']) if d['proposed'] else '',
                recall=ratio(d['r_tp'],d['nr']),precision=ratio(d['r_tp'],d['r_pred']),f1=ratio(2*d['r_tp'],d['nr']+d['r_pred']))
ARMS=['mix','mlp','prompt','hybrid']
ARM_NAME={'mix':'BASELINE-LINEAR','mlp':'NONLINEAR-MLP','prompt':'PROMPT-EPIGATE','hybrid':'HYBRID-CASCADE'}
def check_scores(pr):
    check(len(pr)==3 and all(math.isfinite(u) for u in pr) and abs(sum(map(math.exp,pr))-1)<1e-10,'option normalization')
def verify_event(op,lin,pr,d,lock,m,seed,ev):
    check_scores(pr)
    check(len(lin)==3 and all(math.isfinite(u) for u in lin),'mixture logits')
    if m=='instruct':check((d is not None)==bool(op[2]),'direction coverage')
    else:check(d is None,'unexpected base direction')
    if d is not None:check(math.isfinite(d),'direction margin')
    z=fuse([pr],[lin],lock['weights'][m])[0]
    t=lock['choices'][m+str(seed)]['hybrid']
    check(orient(op,d,lock['direction'])+[choose(raw([z])[0],t)]==ev,'sparse replay')
    return validated(ev)
def ladder(models=MODELS):
    lock=obj('LOCK.json');cells=[];pooled=[];preds=[];pairs=[];by=defaultdict(Counter)
    for m in models:
        for seed in SEEDS:
            key=root(m,seed);trained=list(samples(seed,'train'))
            pick=lock['choices'][m+str(seed)]
            for split in ('id','ood'):
                z=obj(key+'.'+split+'.json')
                rows=list(samples(seed,split));n=len(rows)
                check(n==(456 if split=='id' else 2448) and all(len(v)==n for v in z.values()),'gate cardinality')
                events=[];prompt=[]
                for i,(j,pr,d) in enumerate(z['scores']):
                    check(i==j,'prompt order')
                    events.append(verify_event(z['ptr'][i],z['mix'][i],pr,d,lock,m,seed,z['events'][i]))
                    prompt.append(pr)
                arms={k:z[k] for k in ARMS[:2]}
                arms.update(prompt=prompt,hybrid=fuse(prompt,z['mix'],lock['weights'][m]))
                arms.update(controls(trained,rows,z['lens']))
                banks=[('id',slice(None))] if split=='id' else [('ood',slice(912)),('matched',slice(912,None))]
                for part,section in banks:
                    rr=rows[section];ee=events[section];calls={}
                    for arm,logits in arms.items():
                        values=raw(logits[section])
                        check(all(math.isfinite(v) for pair in values for v in pair),'margins')
                        c=counts(rr,values,pick[arm],ee)
                        fields=list(c)
                        cells.append(dict(model=m,seed=seed,bank=part,arm=arm,**c,**rates(c)))
                        calls[arm]=[choose(u,pick[arm]) for u in values]
                        if arm not in ARMS:continue
                        for r,a in zip(rr,calls[arm],strict=True):
                            kind,cue,j=r[:3];gold=LABEL[KINDS.index(kind)]
                            by[m,part,arm,kind,cue,j].update(n=1,A=a==0,N=a==1,R=a==2,correct=a==gold)
                    if part=='matched':
                        for i in range(0,len(rr),8):
                            group=rr[i:i+8]
                            check(kinds_of(group)==list(range(8)) and len({r[3:7] for r in group})==1,'octet')
                            pairs.append(dict(model=m,seed=seed,octet=group[0][3],**{a:int(calls[a][i:i+8]==LABEL) for a in ARMS}))
                    for i,(r,e) in enumerate(zip(rr,ee,strict=True)):
                        kind,cue,j,group,x,rid,y,s=r
                        check(calls['hybrid'][i]==e[4],'hybrid replay')
                        preds.append(dict(model=m,seed=seed,bank=part,kind=kind,cue=cue,frame=j,octet=group,x=x,r=rid,y=y,
                            **{arm:'ANR'[c[i]] for arm,c in calls.items()},px=e[0],pr=''.join(map(str,e[1])),py=e[2],exact=int(e[:3]==(x,[rid],y))))
    for m,part,arm in sorted({(c['model'],c['bank'],c['arm']) for c in cells}):
        group=[c for c in cells if (c['model'],c['bank'],c['arm'])==(m,part,arm)]
        check(len(group)==3,'three fits')
        data={f:(mean if f in ('auc','ap') else sum)(c[f] for c in group) for f in fields}
        pooled.append(dict(model=m,bank=part,arm=arm,**data,**rates(data)))
    return dict(METRICS=cells,POOLED=pooled,PREDICTIONS=preds,PAIRS=pairs,
        CUES=[dict(model=m,bank=b,arm=a,kind=k,cue=c,frame=j,**v) for (m,b,a,k,c,j),v in sorted(by.items())])
def extraction():
    from audit52 import random_order
    lock=obj('LOCK.json')
    m='instruct';ct=defaultdict(Counter);frames=defaultdict(Counter);sparse=[];unique=defaultdict(set)
    for seed in SEEDS:
        def assess(keys,op,d,target,frame=-1,text=None):
            for arm,t in [('SPAN-PTR',None),('DIR',0),('LOCKED',lock['direction'])]:
                ev=orient(op,d,t)
                x,rs,y=validated(ev+[1])[:3]
                values=dict(n=1,proposed=int(bool(y)),swapped=int(op!=ev),exact=int((x,rs,y)==target if target else not y),
                    reversed=int(bool(target) and (y,rs,x)==target),null=int(not y),read=int(bool(x and not y)))
                if text and y:unique[arm].add(text)
                for key in keys:
                    for s in [seed,0]:ct[s,arm,key].update(**values)
                    if frame>=0:frames[arm,key,frame].update(**values)
        base=root(m,seed)
        z=obj(base+'.ood.json')
        for i,r in enumerate(list(samples(seed,'ood'))[:912]):
            kind,cue,j,group,x,rid,y,s=r
            assess([kind]+([cue] if kind=='retraction' else []),z['ptr'][i],z['scores'][i][2],(x,[rid],y),j)
        lens,ev,lookup=read_bank(m,seed)
        ss=textbank(m,seed);items=obj(base+'.sparse.json')
        operands={s:(ev[s][:4],None) for s in ss}
        check([e[0] for e in items]==[j for j,s in enumerate(ss) if ev[s][2]],'candidate coverage')
        for j,op,z,pr,d in items:
            verify_event(op,z,pr,d,lock,m,seed,ev[ss[j]])
            operands[ss[j]]=op,d
        bg=prose_list()
        check(len(bg)==len(set(bg))==6004,'background')
        for s in bg:assess(['prose'],*operands[s],None,text=s)
        sparse.append(dict(seed=seed,distinct=len(ss),prompts=len(items),prose=len(bg),prose_prompts=sum(bool(ev[s][2]) for s in bg)))
        for tr in tasks(m,seed):
            for j,s in zip([0]+random_order(tr),tr['base'],strict=True):
                a,r,b=tr['facts'][j]
                frame=next(i for i,(k,c,f) in enumerate(forms('ood')[:7]) if f.format(x=a,r=REL[r],y=b)==s)
                assess(['grid_all','grid_clean' if tr['t']<=262144 else 'grid_512'],*operands[s],(a,[r],b),frame)
    return dict(EXTRACTOR=[dict(seed=s,arm=a,kind=k,**v,distinct_prose_fp=len(unique[a]) if not s and k=='prose' else '') for (s,a,k),v in sorted(ct.items())],
        FRAMES=[dict(arm=a,kind=k,frame=f,**v) for (a,k,f),v in sorted(frames.items())],SPARSE=sparse)
