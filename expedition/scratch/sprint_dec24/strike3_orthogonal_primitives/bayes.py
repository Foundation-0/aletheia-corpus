from common import *
def deck(seed,cuts):
    rng=random.Random(seed)
    rows=[range(k) for k in range(1,31)] if cuts else [rng.sample(range(31),15) for _ in range(128)]
    return np.array([[int(i in r) for i in range(31)] for r in rows],dtype=np.int64)

def enumerate_policy(rows):
    # Exhaust transcripts, exact expected MAP accuracy for the greedy design.
    p=np.ones((1,31),np.int64)
    for step in range(10):
        choice=abs(2*(p@rows.T)-p.sum(1,keepdims=True)).argmin(1)
        mask=rows[choice]
        p=np.vstack([p*(1+18*mask),p*(19-18*mask)])
    return [int(p.max(1).sum()),31*20**10]

def run(rows,data,policy,answer=None):
    u,bits,noise,rand=data
    n=len(u)
    i=t.arange(n,device=D)
    # Exact integer weights. Binary symmetric noise makes h(E l)-h(.05)
    # strictly decreasing in absolute split imbalance. FP64 dot is exact here.
    p=t.ones(n,31,dtype=t.long,device=D)
    b=t.ones(n,10,2,dtype=t.long,device=D)
    visits=t.zeros(n,10+len(rows),dtype=t.long,device=D)
    # Objective is a factor index and a bijection of its labels. Independent
    # factors have exactly zero information. Every read of the requested
    # factor has positive information under full support.
    if answer is None: answer=(10,t.arange(31,device=D))
    factor,labels=answer
    is_bit=factor<10
    actions=[]
    for j in range(10):
        if policy=='fixed':
            a=t.full_like(i,10+((3*j+2) if len(rows)==30 else j))
        elif policy=='random': a=rand[:,j]
        elif policy=='answer' and is_bit:
            prob=b[:,:,1].double()/b.sum(2)
            r1=.05+.9*prob
            scores=-(r1*r1.log2()+(1-r1)*(1-r1).log2())-0.28639695711595625
            a=scores.masked_fill(t.arange(10,device=D)!=factor,-1).argmax(1)
        else:
            total=p.sum(1,keepdim=True)
            left=p.cumsum(1)[:,:30] if policy=='bisect' else (p.double()@rows.T).long()
            imb=(2*left-total).abs()
            a=imb.argmin(1)+10
            if policy=='world':
                # Each unvisited bit has exact zero imbalance, strictly better
                # than every row of the odd-sized, still uniform target deck.
                bi=(b[:,:,0]-b[:,:,1]).abs().double()/b.sum(2)
                a=t.cat([bi,imb.double()/total],1).argmin(1)
        actions.append(a)
        v=visits[i,a]
        visits[i,a]=v+1
        r=rows[(a-10).clamp_min(0)].long()
        q=a.clamp_max(9)
        obs=t.where(a<10,bits[i,q],r[i,u]) ^ noise[i,a,v]
        p=p*t.where((a[:,None]>=10)&(r==obs[:,None]),19,1)
        b[i,q,obs]=b[i,q,obs]*t.where(a<10,19,1)
    # First-index MAP in the requested answer coordinates.
    weights=b[:,factor] if is_bit else p
    pred=weights[:,labels.argsort()].argmax(1)
    return pred,t.stack(actions,1)

def trial(seed,cuts):
    setup(seed+int(cuts)*100)
    r=deck(seed,cuts)
    limit=enumerate_policy(r)
    if cuts: assert limit[0]==301358130342982
    rows=t.tensor(r,device=D,dtype=t.double)
    m=len(r)+10
    n=8192
    gs=[(10,t.arange(31,device=D)),(0,t.arange(2,device=D)),(10,t.arange(30,-1,-1,device=D))]
    scores={k:0 for k in ['answer','world','fixed','random']+(['bisect'] if cuts else [])}
    reversal=sham=bit_correct=world_bad=0
    for block in range(16):
        data=(t.randint(31,(512,),device=D),t.randint(2,(512,10),device=D),
              (t.rand(512,m,10,device=D)<.05).long(),t.randint(m,(512,10),device=D))
        out={k:run(rows,data,k) for k in scores}
        for k,(pred,acts) in out.items():
            scores[k]+=int((pred==data[0]).sum())
        if cuts: assert t.equal(out['answer'][1],out['bisect'][1])
        world_bad+=int((out['world'][1]!=t.arange(10,device=D)).sum())
        if block<8:
            pred,acts=out['answer']
            bit,other=run(rows,data,'answer',gs[1])
            renamed,control=run(rows,data,'answer',gs[2])
            reversal+=int(((acts[:,0]==(24 if cuts else 10))&(other[:,0]==0)).sum())
            sham+=int((acts!=control).any(1).sum())
            bit_correct+=int((bit==data[1][:,0]).sum())
        if block==0:
            ms=race({k:lambda k=k:run(rows,data,k) for k in scores})
    assert world_bad==0
    emit('A',seed=seed,deck='cuts' if cuts else 'subset',n=n,correct=scores,ms=ms,
         paired=4096,reversed=reversal,sham_changes=sham,bit_correct=bit_correct,
         exact=limit,world_bad=world_bad,posterior_bytes_per_case=51*8,
         deck_sha=hashlib.sha256(r.tobytes()).hexdigest())
