"""Read-only archive checks. No parent predictions participate in the lock."""
from register52 import PREV,MODELS
from analysis52 import *
@lru_cache(None)
def archived(name):
    pins={line[66:]:line[:64] for line in (PREV/'SHA256SUMS').read_text().splitlines()}
    check(pins[name]==digest(PREV/name),'archive '+name)
    return PREV/name
def paired_grid(out):
    old={(int(r['seed']),int(r['length']),r['condition'],int(r['trial'])):r for r in readcsv(archived('E2E_OUTPUTS.csv')) if r['model']=='instruct' and r['method']=='GATE'}
    paired=defaultdict(Counter)
    for z in out:
        if z['method']!='GATE':continue
        k=z['seed'],z['length'],z['condition'],z['trial']
        r=old.pop(k)
        check(z['target']==r['target'] and z['pin']==r['pin'] and z['hops']==int(r['hops']),'grid match')
        before,now=int(r['correct']),z['correct']
        paired[k[1],k[2]].update(n=1,previous=before,current=now,gained=now>before,lost=now<before)
    check(not old,'parent coverage')
    return [dict(length=t,condition=b,**z) for (t,b),z in sorted(paired.items())]
def paired_linear():
    lock=obj('LOCK.json')
    out=[]
    for m in MODELS:
        for seed in SEEDS:
            f=root(m,seed)
            val=obj(f+'.val.json')
            old=obj(archived(f+'.val.json'))
            check(val['train_lens']==old['train_lens'] and val['lens']==old['lens'],'validation pairing')
            t=lock['choices'][m+str(seed)]['mix']
            for split in ['id','ood']:
                a=obj(archived(f+'.'+split+'.json'));b=obj(f+'.'+split+'.json')
                check(a['lens']==b['lens'],'bank pairing')
                for bank,section in ([('id',slice(None))] if split=='id' else [('ood',slice(912)),('matched',slice(912,None))]):
                    aa=a['mix'][section];bb=b['mix'][section]
                    out.append(dict(model=m,seed=seed,bank=bank,n=len(aa),validation_logits_equal=int(val['mix']==old['mix']),
                        max_delta=max(abs(x-y) for u,v in zip(aa,bb,strict=True) for x,y in zip(u,v,strict=True)),
                        decisions_changed=sum(choose(x,t)!=choose(y,t) for x,y in zip(raw(aa),raw(bb),strict=True))))
    return out
def anatomy(t):
    ix={(r['model'],r['bank'],r['arm']):r for r in t['POOLED']}
    by={(r['model'],r['arm'],r['frame']):r for r in t['CUES'] if r['bank']=='ood'}
    rows=[]
    for m in MODELS:
        for k in ARMS:
            def count(j,cue,action):
                z=by[m,k,j]
                check(z['n']==72 and z['cue']==cue,'anatomy')
                return z[action]
            rows.append(dict(model=m,arm=k,double_A=count(14,'false','A'),fantasy_A=count(30,'fantasy','A'),ended_R=count(35,'ended','R'),
                formerly_R=count(32,'formerly','R'),longer_R=count(34,'longer','R'),used_R=count(33,'used','R'),
                r_f1=ix[m,'ood',k]['f1'],octets=ix[m,'matched',k]['octets']))
    return rows
def disagreements(pred):
    stats=defaultdict(Counter)
    for r in pred:
        if r['bank']!='ood':continue
        gold='ANR'[LABEL[KINDS.index(r['kind'])]]
        for a,b in [('mix','mlp'),('mix','prompt'),('mix','hybrid'),('prompt','hybrid')]:
            x=r[a]==gold;y=r[b]==gold
            for frame in [r['frame'],-1]:
                stats[r['model'],a,b,frame].update(n=1,both=x and y,gained=y and not x,lost=x and not y,neither=not x and not y)
    return [dict(model=m,first=a,second=b,frame=f,**v) for (m,a,b,f),v in sorted(stats.items())]

def scope_check():
    """Post-lock polarity diagnostic. Same 'false' cue, different syntax, independent entities."""
    lock=obj('LOCK.json');result=[]
    for m in MODELS:
        for seed in SEEDS:
            z=obj(root(m,seed)+'.ood.json')
            pick=lock['choices'][m+str(seed)]
            prompt=[u for i,u,d in z['scores']]
            for arm,logits in [('mix',z['mix']),('mlp',z['mlp']),('prompt',prompt),('hybrid',fuse(prompt,z['mix'],lock['weights'][m]))]:
                ad=raw(logits)
                double=ad[14*24:15*24];single=ad[19*24:20*24]
                auc=ranking([0]*24+[1]*24,[a for a,d in double+single])[0]
                result.append(dict(model=m,seed=seed,arm=arm,double_A=sum(choose(v,pick[arm])==0 for v in double),
                    single_A=sum(choose(v,pick[arm])==0 for v in single),single_N=sum(choose(v,pick[arm])==1 for v in single),auc=auc,
                    mean_double=mean(a for a,d in double),mean_single=mean(a for a,d in single)))
    return result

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

def write_flow():
    """Trace each plain frame from identification to correct commitment."""
    from audit52 import random_order
    ct=defaultdict(Counter)
    for seed in SEEDS:
        _,_,bank=read_bank('instruct',seed)
        for tr in cases(seed):
            for j,s in zip([0]+random_order(tr),tr['base'],strict=True):
                a,r,b=tr['facts'][j]
                frame=next(i for i,(k,c,f) in enumerate(forms('ood')[:7]) if f.format(x=a,r=REL[r],y=b)==s)
                x,rs,y,priority,g=bank[s]
                correct=(x,rs,y)==(a,[r],b)
                rev=(x,rs,y)==(b,[r],a)
                for length in (tr['t'],0):
                    ct[length,frame].update(n=1,null=not y,reversed=rev,other=bool(y) and not(correct or rev),exact=correct,
                        withheld=correct and g!=0,written=correct and g==0)
    return [dict(length=t,frame=f,**v) for (t,f),v in sorted(ct.items())]

def uncalibrated():
    # Answer-alphabet argmax (no new prompts or tuning). Ties use the A, then R convention.
    result=[]
    for m in MODELS:
        for seed in SEEDS:
            z=obj(root(m,seed)+'.ood.json')
            ad=raw([u for _,u,_ in z['scores'][:912]])
            rr=list(samples(seed,'ood'))[:912]
            for method,t in [('argmax',dict(T=1,a=0,d=0)),('calibrated',obj('LOCK.json')['choices'][m+str(seed)]['prompt'])]:
                c=counts(rr,ad,t,z['events'][:912])
                pred=[choose(u,t) for u in ad]
                result.append(dict(model=m,seed=seed,method=method,double_A=pred[336:360].count(0),single_A=pred[456:480].count(0),
                    formerly_R=pred[768:792].count(2),fantasy_A=pred[720:744].count(0),**c,**rates(c)))
    return result
def historical_gates():
    """Re-tabulate the original linear study separately from the same-input rerun."""
    out=[];prior=readcsv(archived('POOLED.csv'))
    for m in MODELS:
        rows=[r for r in readcsv(archived('PREDICTIONS.csv')) if r['bank']=='ood' and r['model']==m]
        check(len(rows)==2736,'archive size')
        expected=[r for s in SEEDS for r in list(samples(s,'ood'))[:912]]
        for a,b in zip(rows,expected,strict=True):
            check((a['kind'],a['cue'],a['x'],int(a['r']),a['y'])==(b[0],b[1],b[4],b[5],b[6]),'archive bank')
        old,=[r for r in prior if r['bank']=='ood' and r['model']==m and r['arm']=='mix']
        octets,=[r['octets'] for r in prior if r['bank']=='matched' and r['model']==m and r['arm']=='mix']
        stats=Counter((int(z['frame']),int(z['action'])) for z in rows)
        out.append(dict(model=m,auc=float(old['auc']),conditional=float(old['conditional']),contrast=int(old['contrast']),double_A=stats[14,0],fantasy_A=stats[30,0],
          formerly_R=stats[32,2],used_R=stats[33,2],longer_R=stats[34,2],ended_R=stats[35,2],r_f1=float(old['f1']),octets=int(octets)))
    return out
