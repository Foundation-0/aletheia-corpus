from design48 import SEEDS, REL, Q, QV, KINDS, LABEL, vocabs, samples, filler, dump, random
from engine52 import *
def data(seed,part):
    rng=random.Random(seed+(47 if part=='train' else 48))
    rows=list(samples(seed,part))
    task=[(r[4],r[6],r[7]) for r in rows]
    extras=[]
    for i in range(720 if part=='train' else 120):
        a=rng.choice(vocabs()[seed,part])
        chain=rng.choices(REL,k=i%4+1)
        extras.append((a,'',rng.choice(Q if part=='train' else QV).format(x=a,r=' of the '.join(chain))))
    extras.extend(('','',s) for s in rng.sample(filler(part),1000 if part=='train' else 240))
    return task+extras,[LABEL[KINDS.index(r[0])] for r in rows]
@torch.no_grad()
def features(enc,data):
    texts=[v[-1] for v in data]
    es=enc.encode(texts)
    k=max(len(spans(s)) for s in texts)
    x=torch.empty(len(texts),5,k+1,enc.d,dtype=torch.bfloat16,device='cuda')
    ms=[]
    for i in range(0,len(texts),96):
        ids,idx,m,_=prep(texts[i:i+96],es[i:i+96],count=k)
        x[i:i+96]=enc.embed(cuda(ids),cuda(idx));ms.append(cuda(m))
    return x,torch.cat(ms),cuda(list(map(len,texts))),[len(e.ids) for e in es]
def supervision(data,k):
    truth=[];targets=[];intent=[]
    for a,b,s in data:
        ws=[s[l:r] for l,r in spans(s)]
        tags=[0 if not a else 1 if w in (a,b) else 2+REL.index(w) if w in REL else 0 for w in ws]
        targets.append(tags+[-100]*(k-len(ws)))
        truth.append(1+(max(tags)-2)*k*k+ws.index(a)*k+ws.index(b) if b else 0)
        intent.append(1 if b else 2 if a else 0)
    return cuda(truth),cuda(targets),cuda(intent)
def optimize(net,n,epochs,lr,lossfn):
    opt=torch.optim.AdamW(net.parameters(),lr=lr,weight_decay=.01)
    for epoch in range(epochs):
        for ix in torch.randperm(n,device='cuda').split(128):
            loss=lossfn(ix)
            opt.zero_grad(set_to_none=True);loss.backward()
            torch.nn.utils.clip_grad_norm_(net.parameters(),1.)
            opt.step()
    print(type(net).__name__,'final batch loss',loss.detach().item())
    net.eval()
def one(enc,seed):
    torch.manual_seed(seed)
    td,labels=data(seed,'train');vd,vl=data(seed,'validation')
    x,m,_,tl=features(enc,td)
    v,vm,extent,lens=features(enc,vd)
    print(seed,'hidden',list(x.shape),list(v.shape))
    before=fingerprint(enc.net);start=time.time_ns()
    n=len(labels);mask=m[:,:,2]>0;gold=cuda(labels)
    state={};val={'lens':lens,'train_lens':tl}
    for key,cls in [('mix',Gate),('mlp',MLP)]:
        torch.manual_seed(seed)
        head=cls(enc.d).cuda()
        head.adapt(x[:n],mask[:n])
        optimize(head,n,8,.002,lambda i:F.cross_entropy(head(x[i],mask[i]),gold[i]))
        state[key]={k:w.cpu() for k,w in head.state_dict().items()}
        with torch.no_grad():
            val[key]=head(v[:len(vl)],vm[:len(vl),:,2]>0).tolist()
            val[key+'_weights']=head.mix.softmax(0).tolist()
    torch.manual_seed(seed+1)
    ptr=Biaffine(enc.d).cuda()
    ptr.adapt(x,mask)
    joint,tags,intent=supervision(td,m.size(1))
    k=m.size(1)
    src=(joint-1)//k%k;dst=(joint-1)%k
    def objective(i):
        j,t,w,roles=ptr(x[i],m[i])
        candidates=(tags[i]==1)&(joint[i,None]>0)
        role_label=(torch.arange(k,device='cuda')==dst[i,None]).long()
        aux=F.cross_entropy(roles.transpose(1,2),role_label.masked_fill(~candidates,-100))
        return F.cross_entropy(j,joint[i])+2*F.cross_entropy(t.transpose(1,2),tags[i])+F.cross_entropy(w,intent[i])+aux
    optimize(ptr,len(x),12,.001,objective)
    state['ptr']={k:w.cpu() for k,w in ptr.state_dict().items()}
    with torch.no_grad():
        val['events']=decode_heads(ptr,v,vm,extent).tolist()
    del x,v,ptr,m,vm,head
    ss=[s[-1] for s in vd[:len(vl)]]
    for j,option in enumerate(OPTIONS):
        val['P'+str(j+1)]=enc.score([option.format(clause=s) for s in ss])
    if enc.kind=='instruct':val['dir']=enc.direction(ss,val['events'][:len(vl)])
    end=time.time_ns();after=fingerprint(enc.net)
    check(before==after==enc.before,'fit drift')
    enc.fits.append(dict(seed=seed,before=before,after=after,start=start,end=end))
    root='raw/'+enc.kind+str(seed)
    torch.save(state,root+'.pt')
    dump(root+'.val.json',val)
    print('fit complete',seed)
def run(stage,board,label):
    enc=Encoder(stage.split('0')[0],label)
    for seed in SEEDS:
        one(enc,seed)
        gc.collect();torch.cuda.empty_cache()
    enc.finish()
    del enc.net,enc
