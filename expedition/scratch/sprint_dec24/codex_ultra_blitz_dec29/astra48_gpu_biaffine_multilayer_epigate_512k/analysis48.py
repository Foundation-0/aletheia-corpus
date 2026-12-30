"""Derive held-out results from the locked score files in the standard library."""
from metrics48 import *
from fixtures48 import *
from ledger48 import event,pack,Ledger,decode
from statistics import mean
def validated(p):
    check(len(p)==5 and all(type(v)==int for v in p) and 0<=p[1]<=255 and 0<=p[3]<2**32,'record format')
    x,rs,y,s,g=event(p)
    check(g in range(3) and math.isfinite(s) and len(x)<=7 and len(y)<=7 and
          all(r in range(3) for r in rs) and ((not x and not rs and not y) or (x and (len(rs)==1 if y else 1<=len(rs)<=4))),'record syntax')
    return x,rs,y,s,g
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
def ladder(models):
    cells=[];pooled=[];preds=[];pairs=[];by=defaultdict(Counter);extract=defaultdict(Counter);examples={}
    for m in models:
        for seed in SEEDS:
            key=root(m,seed);trained=list(samples(seed,'train'))
            pick=obj('LOCK.json')['choices'][m+str(seed)]
            lengths,_,bank=read_bank(m,seed)
            for s in prose_list():
                x,rs,y,margin,g=bank[s]
                extract[m,seed,'prose'].update(n=1,emitted=bool(y),authorized=bool(y and g==0),exact=int(not y),query=int(bool(x and not y)))
            for tr in tasks(m,seed):
                if tr['t']>262144:continue
                for s in tr['base']:
                    x,rs,y,margin,g=bank[s]
                    good=int(bool(y) and (x,rs[0],y) in tr['facts'])
                    extract[m,seed,'grid_clean'].update(n=1,emitted=bool(y),authorized=int(good and g==0),exact=good,query=0)
            for split in ('id','ood'):
                scores=obj(key+'.'+split+'.json')
                rows=list(samples(seed,split))
                check(len(rows)==len(scores['lens'])==len(scores['mix'])==len(scores['events']),'test cardinality')
                events=[validated(p) for p in scores['events']]
                z=controls(trained,rows,scores['lens'])
                z['mix']=scores['mix']
                if m=='smol':z['single']=scores['single']
                banks=[('id',slice(None))] if split=='id' else [('ood',slice(912)),('matched',slice(912,None))]
                for part,section in banks:
                    rr=rows[section];ee=events[section]
                    for arm,logits in z.items():
                        values=raw(logits[section])
                        c=counts(rr,values,pick[arm],ee)
                        cells.append(dict(model=m,seed=seed,bank=part,arm=arm,**c,**rates(c)))
                    pred=[choose(u,pick['mix']) for u in raw(z['mix'][section])]
                    if part=='matched':
                        lens=scores['lens'][section]
                        for i in range(0,len(rr),8):
                            group=rr[i:i+8];chars=[len(z[-1]) for z in group]
                            check(kinds_of(group)==list(range(8)) and len({r[3:7] for r in group})==1,'octet')
                            pairs.append(dict(model=m,seed=seed,octet=group[0][3],chars_min=min(chars),chars_max=max(chars),
                                tokens_min=min(lens[i:i+8]),tokens_max=max(lens[i:i+8]),correct=sum(a==b for a,b in zip(pred[i:i+8],LABEL)),exact=int(pred[i:i+8]==LABEL)))
                    for r,e,p,logits in zip(rr,ee,pred,z['mix'][section],strict=True):
                        kind,cue,j,group,x,rid,y,s=r;label=LABEL[KINDS.index(kind)]
                        check(e[4]==p,'GPU margin')
                        exact=int(e[:3]==(x,[rid],y))
                        key2=m,part,kind,cue,j
                        by[key2].update(n=1,A=p==0,N=p==1,R=p==2,correct=int(p==label),proposed=bool(e[2]),exact=exact)
                        if p!=label or not exact:examples.setdefault(key2,s)
                        if part=='ood':
                            extract[m,seed,kind].update(n=1,emitted=bool(e[2]),authorized=int(exact and p==label),exact=exact,query=int(bool(e[0] and not e[2])))
                        preds.append(dict(model=m,seed=seed,bank=part,kind=kind,cue=cue,frame=j,octet=group,x=x,r=rid,y=y,
                            A=logits[0],N=logits[1],R=logits[2],action=p,px=e[0],pr=''.join(map(str,e[1])),py=e[2],exact=exact))
    fields=list(counts(rr,values,pick[arm],ee))
    for m,part,arm in sorted({(c['model'],c['bank'],c['arm']) for c in cells}):
        group=[c for c in cells if (c['model'],c['bank'],c['arm'])==(m,part,arm)]
        check(len(group)==3,'three fits')
        d={f:(mean if f in ('auc','ap') else sum)(c[f] for c in group) for f in fields}
        pooled.append(dict(model=m,bank=part,arm=arm,**d,**rates(d)))
    return dict(METRICS=cells,POOLED=pooled,PREDICTIONS=preds,PAIRS=pairs,
                CUES=[dict(model=k[0],bank=k[1],kind=k[2],cue=k[3],frame=k[4],**v,example=examples.get(k,'')) for k,v in sorted(by.items())],
                EXTRACTOR=[dict(model=m,seed=s,kind=k,**v) for (m,s,k),v in sorted(extract.items())])
