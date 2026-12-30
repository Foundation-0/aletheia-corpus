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
def off_target():
    """Distinguish destruction of live facts from creation of a spurious new key."""
    def entries(buf):
        ks=struct.unpack_from('<32Q',buf);vs=struct.unpack_from('<32Q',buf,256)
        mask=2**56-1
        return {(decode(k&mask),(k>>56)-1):decode(v&mask) for k,v in zip(ks,vs) if k}
    ct=defaultdict(Counter)
    for seed in SEEDS:
        for t,i,b,pin,n,prior,post,h,a in load(root('instruct',seed)+'.trials.gz'):
            if b not in ('retract','update'):continue
            tr=trial(seed,t,i);x,r,y=tr['facts'][tr['hops']-1]
            before,after=[entries(bytes.fromhex(u[1280:])) for u in (prior,post)]
            target=(x,r)
            before.pop(target,None);after.pop(target,None)
            ct[t,b].update(n=1,watched=len(before),inserted=len(set(after)-set(before)),deleted=len(set(before)-set(after)),
                changed=sum(before[k]!=after[k] for k in before.keys()&after.keys()))
    return [dict(length=t,condition=b,**d) for (t,b),d in sorted(ct.items())]

def polarity(t):
    # Same frame indices and contrast as the 52 post-lock diagnostic.
    by={(r['model'],r['arm'],r['frame']):r for r in t['CUES'] if r['bank']=='ood'}
    out=[]
    for m in MODELS:
        for a in ARMS:
            def count(j,k):
                z=by[m,a,j]
                check(z['n']==72,'polarity group size')
                return z[k]
            aucs=[]
            for s in SEEDS:
                scores=[]
                d=obj(root(m,s)+'.ood.json')
                w=obj('LOCK.json')['choices'][m+str(s)][a]['w']
                for j in [14,19]:
                    for i in range(j*24,(j+1)*24):
                        _,l,u=d['stage'][i]
                        z=evidence(a,d['prompts'][i],l,w)
                        scores.append(z[0]-max(z[1:]))
                aucs.append(ranking([0]*24+[1]*24,scores)[0])
            out.append(dict(model=m,arm=a,double_A=count(14,'A'),single_A=count(19,'A'),scope_auc=mean(aucs),
                fantasy_A=count(30,'A'),ended_R=count(35,'R'),formerly_R=count(32,'R'),longer_R=count(34,'R'),used_R=count(33,'R')))
    return out
def paired(t):
    # Within-trial comparison. No arbitrary reassignment of test trials.
    old=Path('../astra52_gpu_sparse_prompt_epigate_512k')
    f=old/'E2E_OUTPUTS.csv'
    check(digest(f)+'  '+f.name in (old/'SHA256SUMS').read_text().splitlines(),'paired records')
    index={(int(r['seed']),int(r['length']),int(r['trial']),r['condition']):r for r in readcsv(f) if r['method']=='GATE'}
    ct=defaultdict(Counter)
    for r in t['E2E_OUTPUTS']:
        if r['method']!='GATE':continue
        n=r['length'];b=r['condition']
        prev=index.pop((r['seed'],n,r['trial'],b))
        check(prev['pin']==r['pin'] and prev['target']==r['target'],'same trial bytes')
        x,y=int(prev['correct']),r['correct']
        ct[n,b].update(n=1,both=x*y,gained=(1-x)*y,lost=x*(1-y),neither=(1-x)*(1-y))
    check(not index,'all matched')
    return [dict(length=n,condition=b,**v) for (n,b),v in sorted(ct.items())]
def raw_proposals():
    from audit54 import random_order
    stats=defaultdict(Counter);threshold=obj('LOCK.json')['threshold']
    def evaluate(key,cand,x,r,y):
        a,rs,b,*_=event(cand[:4]+[1])
        emitted=bool(operand(cand,threshold)[2])
        stats[key].update(n=1,best_exact=(a,rs,b)==(x,[r],y),best_reversed=(b,rs,a)==(x,[r],y),
                          emitted=emitted,above_threshold=bits(cand[4])>=threshold,suppressed_exact=not emitted and (a,rs,b)==(x,[r],y))
    for seed in SEEDS:
        d=obj(root('instruct',seed)+'.ood.json')
        for i,(kind,cue,j,group,x,r,y,s) in enumerate(samples(seed,'ood')):
            evaluate(('main-' if i<912 else 'matched-')+kind,d['stage'][i][0],x,r,y)
        stage={s:row[0] for s,row in zip(textbank('instruct',seed),load(root('instruct',seed)+'.stage.gz'),strict=True)}
        for tr in cases(seed):
            for j,s in zip([0]+random_order(tr),tr['base'],strict=True):evaluate('clean',stage[s],*tr['facts'][j])
    return [dict(group=k,**v) for k,v in sorted(stats.items())]
def routing_effect():
    """Descriptive argmax comparison on the same logged scores. No refit or new ledger runs."""
    ct=defaultdict(Counter)
    for seed in SEEDS:
        _,ev,_=read_bank('instruct',seed)
        bank=textbank('instruct',seed)
        scores={bank[i]:z for i,pr,z in load(root('instruct',seed)+'.scores.gz')}
        for tr in cases(seed):
            for b,items in tr['branches'].items():
                for s in items:
                    for length in (tr['t'],0):
                        d=ct[length,b]
                        d.update(total=1,proposed=int(s in scores))
                        if s not in scores:continue
                        v=scores[s];a=max(range(3),key=v.__getitem__);g=ev[s][-1]
                        d.update(raw_A=int(a==0),cal_A=int(g==0),new_A=int(g==0 and a!=0),lost_A=int(g!=0 and a==0),
                            raw_R=int(a==2),cal_R=int(g==2),lost_R=int(a==2 and g!=2),new_R=int(a!=2 and g==2))
    return [dict(length=n,condition=b,**v) for (n,b),v in sorted(ct.items())]
def veto_audit():
    """Re-evaluate the pre-veto ternary decision at the veto arm's own calibration."""
    result=[];lock=obj('LOCK.json')
    for m in MODELS:
        for part in ['val','ood','matched']:
            changed=Counter()
            for seed in SEEDS:
                w=lock['choices'][m+str(seed)][VETO]['w']
                d=obj(root(m,seed)+('.val.json' if part=='val' else '.ood.json'))
                gold=Y*48 if part=='val' else [LABEL[KINDS.index(k)] for k,*_ in samples(seed,'ood')]
                indices=range(384) if part=='val' else range(912) if part=='ood' else range(912,len(gold))
                for i in indices:
                    _,linear,mlp=d['stage'][i]
                    final,z=dispatch(VETO,d['prompts'][i],linear,mlp,w)
                    before=decision(THREEWAY,z,None,w)
                    if final==before:continue
                    check(final==1 and before!=1 and 0<=z[before]-z[1]<=w['weak'],'abstention')
                    changed.update(vetoes=1,true_N=gold[i]==1,true_A=gold[i]==0,true_R=gold[i]==2,correct_lost=before==gold[i],
                                   double_lost=part=='ood' and i//24==14 and before==0)
            result.append(dict(model=m,bank=part,**{k:changed[k] for k in ['vetoes','true_N','true_A','true_R','correct_lost','double_lost']}))
    return result
