from bank54 import *
from engine54 import *
from fit52 import supervision,optimize

@torch.no_grad()
def hidden(enc,rows):
    texts=[v[-1] for v in rows];es=enc.encode(texts)
    k=max(len(spans(s)) for s in texts)
    x=torch.empty(len(texts),6,k+1,enc.d,dtype=torch.bfloat16,device='cuda')
    ms=[]
    for i in range(0,len(texts),96):
        ids,idx,m,_=prep(texts[i:i+96],es[i:i+96],count=k)
        x[i:i+96]=enc.embed(cuda(ids),cuda(idx));ms.append(cuda(m))
    return x,torch.cat(ms)
def fit(enc,seed):
    td=training(seed);vd=development(seed)
    key=enc.kind+str(seed)
    plan=obj('PREREGISTRATION.json')['quarantine']['banks']
    for part,rows in [('train',td),('validation',vd)]:
        check(audit(rows)==plan[str(seed)+part],'development data')
    x,m=hidden(enc,td)
    n=sum(bool(row[3]) for row in td)
    y=cuda([LABEL[KINDS.index(row[0])] for row in td[:n]])
    mask=m[:,:,2]>0
    start=time.time_ns();heads={}
    for k,cls in [('mix',Gate),('mlp',MLP)]:
        torch.manual_seed(seed);net=cls(enc.d).cuda()
        net.adapt(x[:n],mask[:n])
        optimize(net,n,8,.002,lambda i:F.cross_entropy(net(x[i],mask[i]),y[i]))
        heads[k]=net
    if enc.kind=='instruct':
        torch.manual_seed(seed+1)
        ptr=Pointer(enc.d).cuda()
        ptr.adapt(x,mask)
        joint,tags,intent=supervision([(a,b,s) for k,a,r,b,s in td],m.size(1))
        k=m.size(1);dst=(joint-1)%k
        def objective(i):
            j,t,w,roles=ptr(x[i],m[i])
            candidates=(tags[i]==1)&(joint[i,None]>0)
            role_label=(torch.arange(k,device='cuda')==dst[i,None]).long()
            aux=F.cross_entropy(roles.transpose(1,2),role_label.masked_fill(~candidates,-100))
            cost=F.cross_entropy(j,joint[i],reduction='none')
            return (cost*(1+2*(joint[i]>0))).mean()+2*F.cross_entropy(t.transpose(1,2),tags[i])+F.cross_entropy(w,intent[i])+aux
        optimize(ptr,len(x),12,.001,objective)
        heads['ptr']=ptr
    del x,m
    state={k:{name:w.cpu() for name,w in net.state_dict().items()} for k,net in heads.items()}
    torch.save(state,'raw/'+key+'.pt')
    with torch.no_grad():
        ss=[r[-1] for r in vd]
        if enc.kind=='base':ss=ss[:384]
        data=stage1(enc,heads,batches(ss,enc.encode(ss)),len(ss))
        prompts=enc.prompts(ss[:384])
        dump('raw/'+key+'.val.json',dict(stage=data,prompts=prompts))
    enc.fits.append(dict(seed=seed,start=start,end=time.time_ns(),sha=digest('raw/'+key+'.pt')))
    print('fit complete',key)
def run(stage,board,label):
    enc=Frozen(stage,label)
    for seed in SEEDS:
        fit(enc,seed)
        gc.collect();torch.cuda.empty_cache()
    enc.finish()
    del enc.net,enc
