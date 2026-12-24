from common import *

def scan(r):
    # Pair reduction then fill odd/even prefixes. O(L) work, O(log L) stages.
    if r.size(1)==1: return r
    end=scan(r[:,1::2]@r[:,::2])
    start=t.cat((r[:,:1],r[:,2::2]@end[:,:-1]),1)
    return t.stack((start,end),2).flatten(1,2)

class Frames(nn.Module):
    def __init__(self,v,d):
        super().__init__()
        self.angles=nn.Parameter(t.randn(v,d//4,6)*.12)
        basis=t.eye(16).view(16,4,4)[[1,2,3,6,7,11]]
        self.register_buffer('skew',(basis-basis.mT).flatten(1))
        self.register_buffer('eye',t.eye(4))
    def rotations(self):
        A=(self.angles@self.skew).unflatten(-1,(4,4))
        return t.linalg.solve_ex(self.eye+A,self.eye-A)[0]
    def forward(self,x):
        return scan(self.rotations()[x])

def transport(g,x):
    return (g@x.unflatten(-1,(-1,4)).unsqueeze(-1)).squeeze(-1).flatten(-2)

class Layer(nn.Module):
    def __init__(self,d,method,inner):
        super().__init__()
        self.norm=nn.LayerNorm(d)
        self.ff=nn.Sequential(nn.LayerNorm(d),nn.Linear(d,inner),nn.GELU(),nn.Linear(inner,d))
        self.method=method
        self.proj=nn.Linear(d,d)
        if method=='ssm':
            self.inp=nn.Linear(d,d)
            self.rate=nn.Parameter(t.linspace(-6,1,d))
        else:
            self.inp=nn.Linear(d,3*d)
            if method=='rope':
                phases=t.outer(t.arange(128),10000**(-t.arange(0,64,2)/64))
                self.register_buffer('c',phases.cos())
                self.register_buffer('s',phases.sin())
    def rope(self,x):
        a,b=x.chunk(2,-1)
        c,s=self.c[:x.size(2)],self.s[:x.size(2)]
        return t.cat([a*c-b*s,a*s+b*c],-1)
    def forward(self,x,g):
        n=x.size(1)
        u=self.inp(self.norm(x))
        if self.method=='ssm':
            # z_t = exp(-softplus(rate))*z_{t-1} + u_t, diagonal linear SSM.
            kernel=t.exp(-F.softplus(self.rate)[:,None]*t.arange(n,device=x.device))
            z=t.fft.irfft(t.fft.rfft(u.transpose(1,2).contiguous(),2*n)*t.fft.rfft(kernel,2*n),2*n)[...,:n].transpose(1,2)
        else:
            q,k,v=u.chunk(3,-1)
            if g is not None: q,k,v=[transport(g.mT,a) for a in (q,k,v)]
            q,k,v=[a.unflatten(-1,(-1,64)).transpose(1,2) for a in (q,k,v)]
            if g is None: q,k=self.rope(q),self.rope(k)
            z=F.scaled_dot_product_attention(q,k,v,is_causal=True).transpose(1,2).flatten(2)
            if g is not None: z=transport(g,z)
        x=x+self.proj(z)
        return x+self.ff(x)

class Model(nn.Module):
    def __init__(self,method,v,c):
        super().__init__()
        d={'gru':452,'ssm':320,'so4':320,'rope':320}[method]
        self.embed=nn.Embedding(v,d)
        self.frames=Frames(v,d) if method=='so4' else None
        self.gru=nn.GRU(d,d,4,batch_first=True) if method=='gru' else None
        if self.gru is None:
            width=1600 if method=='ssm' else 1280
            if self.frames is not None: width-=round(v*1.5/8)
            self.layers=nn.ModuleList(Layer(d,method,width) for _ in range(4))
        self.head=nn.Sequential(nn.LayerNorm(d),nn.Linear(d,c))
    def forward(self,x):
        h=self.embed(x)
        if self.gru is not None: h=self.gru(h)[0]
        else:
            g=self.frames(x) if self.frames is not None else None
            for layer in self.layers: h=layer(h,g)
        return self.head(h)

def group_data(rng,n,L,branch):
    maps=np.array(list(itertools.permutations(range(5))))
    index={tuple(g):i for i,g in enumerate(maps)}
    mul=np.array([[index[tuple(p[g])] for g in maps] for p in maps])
    x=rng.integers(120,size=(n,L))
    y=np.empty_like(x)
    state=np.zeros(n,dtype=int)
    for i in range(L):
        a=x[:,i]
        if branch: a=np.where(maps[state,0]>=3,(a+37)%120,a)
        state=mul[a,state]
        y[:,i]=state
    return x,y

def valid(w):
    s=[]
    for a in w:
        if a<4: s.append(a)
        elif not s or s.pop()!=a-4: return False
    return not s

def dyck_data(rng,n,L,deep):
    # Balanced matched pairs. Invalid twin has one bad type or direction.
    x=np.empty((n,L),dtype=np.int64)
    for r in range(0,n,2):
        if deep is None: depth=rng.randint(1,L//2)
        elif deep: depth=rng.randint(3*L//8,L//2)
        else: depth=rng.randint(1,4)
        # A mountain with additional adjacent matching pairs inserted
        # only at gaps that preserve the desired maximum depth.
        left=rng.choices(range(4),k=depth)
        word=left+[a+4 for a in left[::-1]]
        gaps=list(range(depth))+list(range(depth+1,2*depth+1))
        for j in sorted(rng.choices(gaps,k=L//2-depth),reverse=True):
            b=rng.randrange(4)
            word[j:j]=[b,b+4]
        bad=word.copy()
        j=rng.randrange(L)
        bad[j]=word[j]^ (4 if r%4==0 else rng.randint(1,3))
        assert valid(word) and not valid(bad)
        x[r:r+2]=word,bad
    return x,np.tile([[1],[0]],(n//2,1))

def data(seed,task,steps,B,test_n):
    def make(n,L,deep=None,offset=0):
        k=seed*10000+offset
        if task=='dyck': xy=dyck_data(random.Random(k),n,L,deep)
        else: xy=group_data(np.random.default_rng(k),n,L,task=='branch')
        return tuple(t.tensor(a,device=D) for a in xy)
    train=make(steps*B,32)
    tests={}
    for L in (32,64,128):
        for deep in ([False,True] if task=='dyck' else [None]):
            key=str(L)+({True:'_deep',False:'_bounded',None:''}[deep])
            tests[key]=make(test_n,L,deep,L+int(bool(deep)))
    return train,tests

def trial(seed,task,steps=400,B=32,test_n=2048):
    train,tests=data(seed,task,steps,B,test_n)
    methods=['so4','rope','gru','ssm'] if task!='branch' else ['so4']
    models={}
    sample=next(v[0][:B] for k,v in tests.items() if k.startswith('128'))
    for method in methods:
        setup(seed)
        m=Model(method,8 if task=='dyck' else 120,2 if task=='dyck' else 120).to(D)
        models[method]=m
        opt=t.optim.AdamW(m.parameters(),lr=.00045,fused=not cpu)
        sched=t.optim.lr_scheduler.OneCycleLR(opt,.00045,total_steps=steps,pct_start=.1)
        losses=[]
        sync()
        start=time.perf_counter()
        for i in range(steps):
            x,y=[a[i*B:(i+1)*B] for a in train]
            opt.zero_grad(set_to_none=True)
            pred=m(x)
            if task=='dyck': pred=pred[:,-1:]
            loss=F.cross_entropy(pred.flatten(0,1),y.flatten())
            loss.backward()
            nn.utils.clip_grad_norm_(m.parameters(),1.)
            opt.step()
            sched.step()
            if i in (0,steps//2,steps-1): losses.append(loss.item())
        sync()
        seconds=time.perf_counter()-start
        m.eval()
        with t.no_grad():
            counts={}
            for key,(x,y) in tests.items():
                pred=t.cat([m(xb)[:,-1].argmax(1) for xb in x.split(B)])
                counts[key]=int((pred==y[:,-1]).sum())
            checks={}
            if method=='so4':
                R=m.frames.rotations()
                g=m.frames(sample)
                ref=R[sample[:,0]]
                for j in range(1,128): ref=R[sample[:,j]]@ref
                checks=dict(orth=(g.mT@g-m.frames.eye).abs().max().item(),
                     det_err=(t.linalg.det(R)-1).abs().max().item(),
                     comm=(R[0]@R[1]-R[1]@R[0]).abs().max().item(),
                     serial_err=(ref-g[:,-1]).abs().max().item())
            emit('B3b',seed=seed,task=task,model=method,params=params(m),train_s=seconds,
                 steps=steps,batch=B,loss=losses,n=test_n,correct=counts,checks=checks)
        del opt,sched
    with t.no_grad():
        ms=race({k:lambda m=m:m(sample) for k,m in models.items()})
        emit('Btime',seed=seed,task=task,L=128,batch=B,ms=ms)
