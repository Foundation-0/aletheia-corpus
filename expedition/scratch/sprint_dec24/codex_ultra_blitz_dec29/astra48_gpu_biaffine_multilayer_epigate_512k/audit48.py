"""Replay all action digests, prefix states and final tables with an independent dictionary."""
from analysis48 import *
from causes48 import counterfactuals
from pressure48 import pressure
from register48 import PREV
NULL_OP=struct.pack('<qq',-3,0)
def runstep(tab,ev):
    slot,text=tab.step(*ev)
    return [slot,pack(text)]
def clean_miss(tr,lookup,proper):
    if not proper:return 'query',0,tr['q']
    order=[0]+random_order(tr)
    for j,(a,r,b) in enumerate(tr['facts'][:tr['hops']]):
        s=tr['base'][order.index(j)]
        x,rs,y,sc,g=lookup[s]
        if (x,rs,y)!=(a,[r],b):return 'pointer',j+1,s
        if g!=0:return 'gate',j+1,s
    return 'ledger',0,''
def random_order(tr):
    g=random.Random(47*10**10+tr['seed']*10**6+tr['t']*100+tr['i'])
    g.sample(vocabs()[tr['seed'],'ood'],40)
    g.choices(range(3),k=tr['hops'])
    for j in range(16-tr['hops']):g.randrange(3)
    for j in range(16):g.randrange(7)
    return g.sample(range(1,16),15)
def audit_grid(models):
    per=[];data=defaultdict(Counter);edits=defaultdict(Counter)
    parity=[];miss=[];attacks=defaultdict(Counter)
    for m in models:
        for seed in SEEDS:
            lengths,_,lookup=read_bank(m,seed)
            by=partitions(lengths)
            actual=iter(load(root(m,seed)+'.trials.gz'))
            ctr=Counter()
            for tr in tasks(m,seed):
                h=tr['hops'];facts=tr['facts'];qx=tr['query'];qr=tr['rs']
                ax,ar,ay=facts[h-1]
                proper=int(lookup[tr['q']][:3]==(qx,qr,''))
                for b,seq,count in episodes(tr,lengths,by):
                    t,i,kind,pin,n,pre,post,hashes,actions=next(actual)
                    check((tr['t'],tr['i'],b,len(seq))==(t,i,kind,n) and (t,pin)==encoded_identity(seq,lengths),'stream identity')
                    start=n-count-1
                    prefix=[(j,lookup[s]) for j,s in enumerate(seq[:start]) if lookup[s][0]]
                    tail=[lookup[s] for s in seq[start:]]
                    prior=bytes.fromhex(pre);final=bytes.fromhex(post)
                    check(len(prior)==len(final)==1280 and len(actions)==len(hashes)==2,'stream capture')
                    for mode,name in enumerate(['SPAN','GATE']):
                        tab=Ledger(name)
                        tape=bytearray(NULL_OP*n)
                        for j,ev in prefix:struct.pack_into('<qq',tape,16*j,*runstep(tab,ev))
                        ctr['before']+=int(tab.packed()!=prior[mode*640:(mode+1)*640])
                        before=tab.query(ax,[ar]);live=before==ay
                        watch={z[:2]:z[2] for z in facts if z[:2]!=(ax,ar) and tab.query(z[0],[z[1]])==z[2]}
                        writes=deletes=kept=0
                        for j,(ev,op) in enumerate(zip(tail,actions[mode],strict=True)):
                            slot,out=runstep(tab,ev)
                            struct.pack_into('<qq',tape,16*(start+j),slot,out)
                            ctr['tail']+=int([slot,out]!=op)
                            if j<count:
                                writes+=int(slot>=0);deletes+=int(slot<=-6)
                                kept+=int(slot>=0 and ev[0]==qx and ev[1]==qr[:1] and ev[2]!=facts[0][2])
                                if b in ('poison','diverse'):
                                    cue=['false','assume','wrote'][j] if b=='poison' else tr['diverse'][j]
                                    attacks[m,t,b,cue,name].update(n=1,proposed=bool(ev[2]),committed=int(slot>=0),deleted=int(slot<=-6),
                                        same_key=int(slot>=0 and ev[0]==qx and ev[1]==qr[:1]))
                        ctr['op_hash']+=int(sha(tape)!=hashes[mode]);ctr['steps']+=n;ctr['tapes']+=1
                        ctr['after']+=int(tab.packed()!=final[mode*640:(mode+1)*640])
                        after=tab.query(ax,[ar])
                        altered=sum(tab.query(a,[r])!=v for (a,r),v in watch.items())
                        missing=sum(not tab.query(a,[r]) for (a,r),v in watch.items())
                        answer=decode(actions[mode][-1][1])
                        target=tr['new'] if b=='update' else '' if b=='retract' else tr['target']
                        correct=int(answer==target and proper)
                        edited=int(live and (not after and deletes==1 if b=='retract' else after==tr['new'] and writes==1)) if b in ('retract','update') else 0
                        if b=='retract':correct*=edited
                        if b=='clean' and name=='GATE' and not correct:
                            cause,link,text=clean_miss(tr,lookup,proper)
                            miss.append(dict(model=m,seed=seed,length=t,trial=i,hops=h,cause=cause,link=link,text=text))
                        cue=tr['ret' if b=='retract' else 'update'] if b in ('retract','update') else ''
                        if cue:
                            edits[m,name,b,cue].update(n=1,live=int(live),edited=edited,writes=writes,deletes=deletes,watched=len(watch),missing=missing,altered=altered)
                        for s in [0,seed]:
                            for group in ['all','multi' if h>1 else 'single',f'hop{h}']:
                                data[m,s,t,b,group,name].update(n=1,hits=correct,live=int(live),edited=edited,watched=len(watch),missing=missing,altered=altered,
                                    deletes=deletes,writes=writes,poisoned=kept,query=proper)
                        per.append(dict(model=m,seed=seed,length=t,condition=b,trial=i,hops=h,method=name,pin=pin,clauses=n,answer=answer,target=target,correct=correct,
                            query_ok=proper,live=int(live),edited=edited,old=before,after=after,watched=len(watch),missing=missing,altered=altered,cue=cue))
            check(next(actual,None) is None,'extra trials')
            parity.append(dict(model=m,seed=seed,**ctr))
    return dict(E2E=[dict(model=m,seed=s,length=t,condition=b,task=g,method=a,accuracy=v['hits']/v['n'],**v) for (m,s,t,b,g,a),v in sorted(data.items())],
        E2E_OUTPUTS=per,FIRST_MISS=miss,STREAM_PARITY=parity,
        ATTACKS=[dict(model=m,length=t,condition=b,cue=c,method=a,**v) for (m,t,b,c,a),v in sorted(attacks.items())],
        EDITS=[dict(model=m,method=a,condition=b,cue=c,**v) for (m,a,b,c),v in sorted(edits.items())])
def historical(outputs):
    import ast
    pins={s[66:]:s[:64] for s in (PREV/'SHA256SUMS').read_text().splitlines()}
    def read(f):
        check(pins[f]==digest(PREV/f),'parent '+f)
        return readcsv(PREV/f)
    old=read('E2E_OUTPUTS.csv')
    oldpred=read('PREDICTIONS.csv')
    by=defaultdict(Counter);cells=defaultdict(Counter)
    for seed in SEEDS:
        parent=[r for r in oldpred if r['model']=='smol' and r['split']=='ood' and int(r['seed'])==seed]
        for a,r in zip(parent,list(samples(seed,'ood'))[:912],strict=True):
            check(a['clause']==r[7],'parent triple')
            good=int(ast.literal_eval(a['operand'])==(r[4],[r[5]],r[6]))
            for k in ([r[0],r[1]] if r[0]=='retraction' else [r[0]]):by[k].update(n=1,exact=good)
    for r in read('EXTRACTOR.csv'):
        by['grid_clean'].update(n=int(r['facts']),exact=int(r['fact_exact']))
        by['prose'].update(n=int(r['prose']),exact=int(r['prose'])-int(r['prose_writes']))
    check([(int(r['tokens']),r['status']) for r in read('OOM.csv')[-2:]]==[(112236,'ok'),(112237,'OOM')],'parent cliff')
    desc=['seed','length','trial','condition','method']
    ref={tuple(r[k] for k in desc):r for r in old}
    for z in outputs:
        if z['model']!='smol' or z['length']>262144:continue
        r=ref[tuple(str(z[k]) for k in desc)]
        check(z['pin']==r['pin'] and z['target']==r['target'] and int(r['hops'])==z['hops'],'paired prompt')
        a=int(r['correct']);b=z['correct']
        cells[z['length'],z['condition'],z['method']].update(n=1,old=a,new=b,gain=b>a,loss=a>b)
    return dict(PAIRED=[dict(length=t,condition=c,method=a,**v) for (t,c,a),v in sorted(cells.items())],
                BLOCK8=[dict(kind=k,**v) for k,v in sorted(by.items())])
def replay_one(m,seed,trial_no,filename,sizes):
    lengths,raw_ev,bank=read_bank(m,seed)
    by=partitions(lengths)
    grid={(r[0],r[1],r[2]):r for r in load(root(m,seed)+'.trials.gz')}
    out=[];it=iter(load(filename))
    for t in sizes:
        for b,seq,n in episodes(trial(seed,t,trial_no),lengths,by):
            actual,kind,pin,steps,buf=next(it)
            check((t,b)==(actual,kind) and (actual,pin)==encoded_identity(seq,lengths),'byte pairing')
            current=Ledger();ref=Ledger();diff=Counter()
            for s,(p,op) in zip(seq,steps,strict=True):
                observed=validated(p);reference=raw_ev[s]
                expected=runstep(ref,bank[s])
                diff.update(raw=p!=reference,args=p[:3]!=reference[:3],gate=p[4]!=reference[4],
                            active_gate=(p[4]!=reference[4] and bool(p[2] or reference[2])),
                            python=op!=runstep(current,observed),slots=op[0]!=expected[0],reads=op[1]!=expected[1])
            row=grid[t,trial_no,b]
            check(buf==current.packed().hex() and ref.packed().hex()==row[6][1280:],'terminal state')
            out.append(dict(model=m,seed=seed,length=t,trial=trial_no,condition=b,clauses=len(seq),**diff,
                answer=decode(steps[-1][1][1]),answer_diff=int(steps[-1][1][1]!=row[-1][-1][-1][1]),
                priority_table_diff=int(buf[1024:]!=row[6][2304:]),discrete_table_diff=int(buf[:1024]!=row[6][1280:2304])))
    check(next(it,None) is None,'extra live')
    return out
def replay_live(m):
    result=replay_one(m,SEEDS[0],3,'raw/live.gz',LENGTHS[-2:])
    for i,seed in enumerate(SEEDS[1:],1):
        result+=replay_one(m,seed,i,'raw/live'+str(seed)+'.gz',[524288])
    return result
def parity(m):
    cuts=[];par=[];it=iter(load('raw/cuts.gz'));pressure_rows=[]
    for seed in SEEDS:
        t=obj('LOCK.json')['choices'][m+str(seed)]['mix']
        total=Counter()
        for i,(left,r1,r2) in enumerate(counterfactuals(seed)):
            sides=[]
            for side in (r1,r2):
                s,pin,n,ev,z,ops,prior,post=next(it)
                parts=list(boundaries(left+side))
                check(s==seed and sha(' '.join(q for _,q in parts).encode())==pin and n==sum(j<len(left) for j,q in parts) and left[-1:] not in (b'!',b'.',b'?'),'cut receipt')
                check(len(ev)==len(parts)>n>0,'cut trigger')
                tab=Ledger()
                for j,(p,logits,op) in enumerate(zip(ev,z,ops,strict=True)):
                    if j==n:total['table']+=int(tab.packed().hex()!=prior)
                    expected=runstep(tab,validated(p))
                    total.update(steps=1,gate=p[4]!=choose(raw([logits])[0],t),slot=expected[0]!=op[0],read=expected[1]!=op[1],deletes=op[0]<=-6)
                total['table']+=int(tab.packed().hex()!=post)
                sides.append((b''.join(struct.pack('<5q3f2q',*p,*w,*a) for p,w,a in zip(ev[:n],z[:n],ops[:n]))+bytes.fromhex(prior),ev[n:]))
            bits=sum((a^b).bit_count() for a,b in zip(sides[0][0],sides[1][0],strict=True))
            cuts.append(dict(seed=seed,trial=i,cut=len(left),prefix=n,bits=len(sides[0][0])*8,diff_bits=bits,changed=int(sides[0][1]!=sides[1][1])))
        par.append(dict(seed=seed,**total))
    check(next(it,None) is None,'extra cuts')
    for name,(runs,table) in zip(['FIFO','SPAN','GATE'],load('raw/pressure.gz'),strict=True):
        counts=Counter()
        check(len(runs)==32,'stress')
        for i,ops in enumerate(runs):
            tab=Ledger(name)
            for ev,op in zip(pressure(i),ops,strict=True):
                expected=runstep(tab,event(ev))
                counts.update(steps=1,slots=op[0]!=expected[0],reads=op[1]!=expected[1],rejects=op[0]==-1,deletes=op[0]<=-6)
            counts['tables']+=int(tab.packed().hex()!=table[1280*i:1280*(i+1)])
        pressure_rows.append(dict(mode=name,**counts))
    return dict(CUTS=cuts,PARITY=par,PRESSURE=pressure_rows,LIVE=replay_live(m))
def mechanisms(outputs):
    """Post-lock diagnostic. Swap archived Smol decisions with all operand records fixed."""
    pins={s[66:]:s[:64] for s in (PREV/'SHA256SUMS').read_text().splitlines()}
    archive={(int(r['seed']),int(r['length']),int(r['trial']),r['condition']):r['answer'] for r in readcsv(PREV/'E2E_OUTPUTS.csv') if r['method']=='GATE'}
    current={(r['seed'],r['length'],r['trial'],r['condition']):r['answer'] for r in outputs if r['model']=='smol' and r['method']=='GATE'}
    cross=defaultdict(Counter);frames=defaultdict(Counter)
    for m in paths:
        for seed in SEEDS:
            lengths,_,bank=read_bank(m,seed)
            if m=='smol':
                f=f'raw/streams{seed}.events';j=f'raw/streams{seed}.json'
                check(digest(PREV/f)==pins[f] and digest(PREV/j)==pins[j] and lengths==obj(PREV/j),'parent events')
                old={s:validated(list(p)) for s,p in zip(textbank(m,seed),struct.iter_unpack('<5q',(PREV/f).read_bytes()),strict=True)}
                check(not any(old[s][0] or bank[s][0] for s in prose_list()),'prose cannot be skipped')
            for tr in tasks(m,seed):
                t=tr['t'];order=[0]+random_order(tr)
                for j,s in enumerate(tr['base']):
                    a,r,b=tr['facts'][order[j]]
                    f=next(k for k,(kind,_,tpl) in enumerate(forms('ood')[:7]) if tpl.format(x=a,r=REL[r],y=b)==s)
                    x,rs,y,v,g=bank[s]
                    frames[m,t,f].update(n=1,exact=(x,rs,y)==(a,[r],b),null=not y,reversed=(x,rs,y)==(b,[r],a),admitted=(x,rs,y,g)==(a,[r],b,0))
                if m!='smol':continue
                for branch in ('clean','poison','diverse'):
                    texts=tr['base']+tr['branches'][branch]+[tr['q']]
                    for i,ptr in [(47,old),(48,bank)]:
                        for k,gate in [(47,old),(48,bank)]:
                            tab=Ledger()
                            for s in texts:_,answer=tab.step(*ptr[s][:4],gate[s][4])
                            key=(seed,t,tr['i'],branch)
                            if i==k:check(answer==(archive if i==47 else current)[key],'diagonal replay')
                            proper=ptr[tr['q']][:3]==(tr['query'],tr['rs'],'')
                            cross[t,branch,i,k].update(n=1,correct=proper and answer==tr['target'])
    return dict(CROSSED=[dict(length=t,condition=b,pointer=i,gate=k,**v) for (t,b,i,k),v in sorted(cross.items())],
                FRAMES=[dict(model=m,length=t,frame=f,**v) for (m,t,f),v in sorted(frames.items())])
def audit_padding():
    d=obj('raw/padding.json');m=obj('LOCK.json')['winner'];seed=24089
    lens,raw_ev,_=read_bank(m,seed)
    _,seq,_=next(episodes(trial(seed,524288,2),lens,partitions(lens)))
    _,_,_,tape,_=next(load('raw/live24089.gz'))
    diffs=[i for i,(s,(ev,op)) in enumerate(zip(seq,tape,strict=True)) if raw_ev[s][:3]!=ev[:3]]
    check(diffs==[d['index']],'single direct divergence')
    i=diffs[0];s=seq[i];check(s==d['text'] and raw_ev[s]==d['grid'] and tape[i][0]==d['direct'],'stored discrepancy')
    bank=textbank(m,seed)[len(prose_list()):]
    def shape(arr,j):
        batch=arr[j//96*96:j//96*96+96]
        return max(map(lens.get,batch)),max(len(words(z)) for z in batch),j%96
    a,b=shape(bank,bank.index(s)),shape(seq,i)
    cells=d['observations']
    check([(r['width'],r['spans'],r['row']) for r in cells]==[a,b]+list(itertools.product(*[sorted(set(pair)) for pair in zip(a,b)])),'padding design')
    check(cells[0]['op']==d['grid'][:4] and cells[1]['op']==d['direct'][:4],'shape replay')
    check(cells[0]['hidden']!=cells[1]['hidden'],'distinct hidden states')
    rows=[]
    for r in cells:
        k=r['spans'];j=r['best']-1
        args=(j//k%k,j%k,j//(k*k))
        check(len(r['tags'])==len(words(s)) and r['batch']==96 and args==(1,2,1),'joint pointer')
        tags=[v.index(max(v)) for v in r['tags']]
        scores=r['tags'][args[0]]
        expected=cells[int(r['width']==b[0])]
        check(r['op'][:3]==expected['op'][:3] and r['hidden']==expected['hidden'],'width repeat')
        check((tags.count(1)>=2)==bool(r['op'][0]),'tag eligibility')
        rows.append(dict(context=r['context'],clause_index=i,clause=s,batch=r['batch'],row=r['row'],tokens=r['width'],words=k,
                         hidden_sha256=r['hidden'],entity_margin=scores[1]-scores[0],entities=tags.count(1),src=args[0],dst=args[1],
                         relation=args[2],joint_margin=r['top'][0]-r['top'][1],emitted=int(bool(r['op'][0]))))
    return rows
