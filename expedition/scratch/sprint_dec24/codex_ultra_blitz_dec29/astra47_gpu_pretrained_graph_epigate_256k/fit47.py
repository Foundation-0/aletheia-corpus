from engine47 import *
def fit(x,y,mlp):
    l,n,d=x.shape
    std,mu=torch.std_mean(x,dim=1,keepdim=True,correction=0)
    scale=std.clamp_min(1e-5)
    a=(x-mu)/scale
    def param(d,k):
        return [nn.Parameter(torch.randn(l,d,k,device='cuda')*(.3/d**.5)),nn.Parameter(torch.zeros(l,1,k,device='cuda'))]
    w=param(d,32)+param(32,3) if mlp else param(d,3)
    optim=torch.optim.AdamW(w,lr=.01,weight_decay=.01)
    for _ in range(32):
        h=torch.bmm(a,w[0])+w[1]
        if mlp:h=torch.bmm(h.relu(),w[2])+w[3]
        loss=F.cross_entropy(h.flatten(0,1),y.repeat(l))
        optim.zero_grad(set_to_none=True);loss.backward();optim.step()
    return [mu,scale]+[u.detach() for u in w]
def fitptr(enc,seed,x,spans,rows):
    rng=random.Random(seed+47)
    extra=[]
    for i in range(720):
        a=rng.choice(vocabs()[seed,'train'])
        chain=rng.choices(REL,k=i%4+1)
        extra.append((a,'',rng.choice(Q).format(x=a,r=' of the '.join(chain))))
    extra.extend(('','',s) for s in rng.sample(pools()['train'],1000))
    _,v,vs,_=enc.features([s for a,b,s in extra],True,True)
    data=torch.cat([x,v])
    gold=[]
    for (a,b,s),sp in zip([(r[4],r[6],r[7]) for r in rows]+extra,spans+vs,strict=True):
        def tag(w):
            if not a:return 0
            return 1 if w==a else 2 if w==b else 3+REL.index(w) if w in REL else 0
        gold.append([tag(s[i:j]) for i,j,k in sp]+[-100]*(24-len(sp)))
    gold=cuda(gold)
    net=Pointer().cuda()
    opt=torch.optim.AdamW(net.parameters(),lr=.003)
    for _ in range(10):
        for ix in torch.randperm(len(data),device='cuda').split(192):
            z=net(data[ix]);loss=F.cross_entropy(z.flatten(0,1),gold[ix].flatten())
            opt.zero_grad(set_to_none=True);loss.backward();opt.step()
    print('pointer train loss',float(loss.detach()))
    return net.state_dict()
def one(enc,seed):
    m=enc.kind
    torch.manual_seed(seed)
    tr=list(samples(seed,'train'));va=list(samples(seed,'validation'))
    x,px,ws,lens=enc.features([r[-1] for r in tr],m=='smol')
    v,_,_,lv=enc.features([r[-1] for r in va])
    print(seed,'features',x.shape,v.shape)
    y=cuda([LABEL[KINDS.index(r[0])] for r in tr])
    weights={};log=[]
    for j,(pool,head) in enumerate(variants(m)):
        i=j//2;z=fit(x[i],y,j%2)
        log.append(predict_all(z,v[i]).cpu().numpy())
        weights[j]=[w.cpu() for w in z]
    if m=='smol':weights['ptr']={k:w.cpu() for k,w in fitptr(enc,seed,px,ws,tr).items()}
    torch.save(weights,f'raw/{m}{seed}.pt')
    np.stack(log).astype('<f4').tofile(f'raw/{m}{seed}.val')
    dump(f'raw/{m}{seed}.lens.json',dict(train=lens,validation=lv))
    print(seed,'fit complete')
def run(stage,board,label):
    enc=Encoder(stage.split('0')[0],label)
    for seed in SEEDS:one(enc,seed);gc.collect();torch.cuda.empty_cache()
    enc.finish()
