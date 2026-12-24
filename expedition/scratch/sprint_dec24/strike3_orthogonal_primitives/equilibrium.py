from common import *
from torch.utils._python_dispatch import TorchDispatchMode
from torch.utils._pytree import tree_flatten

class Traffic(TorchDispatchMode):
    # Logical dense tensor operands per non-view op. Does not count cache hits,
    # hardware transfers or internal workspaces of fused kernels.
    def __init__(self):
        super().__init__()
        self.read=self.write=0
    def __torch_dispatch__(self,func,types,args=(),kwargs=None):
        kw=kwargs or {}
        out=func(*args,**kw)
        def size(a):
            return sum(x.numel()*x.element_size() for x in tree_flatten(a)[0] if isinstance(x,t.Tensor))
        if not any(r.alias_info for r in func._schema.returns) or func._schema.is_mutable:
            self.read+=size((args,kw))
            self.write+=size(out)
        return out

def family(n,b):
    # Pin one endpoint and draw equivalence / disequivalence edges independently.
    # Each edge s encodes (!u OR s*v) AND (u OR !(s*v)).
    signs=t.randint(2,(b,n-1),device=D)*2-1
    pin=t.randint(2,(b,1),device=D)*2-1
    target=t.cat([pin,signs],1).cumprod(1)
    order=t.rand(b,n,device=D).argsort(1)
    mat=t.zeros(b,n,n,device=D)
    row=t.arange(b,device=D)[:,None]
    mat[row,order[:,:-1],order[:,1:]]=signs.float()
    mat=mat+mat.mT
    src=t.zeros(b,n,device=D).scatter(1,order[:,:1],pin.float())
    feat=t.stack([src,mat.abs().sum(-1),mat.sum(-1)],-1)
    return (feat,mat),target,order,signs

def solved(score,case):
    (feat,_),target,order,signs=case
    y=t.where(score>0,1,-1).gather(1,order)
    pin=feat[:,:,0].gather(1,order[:,:1])
    u=y[:,:-1]>0
    v=y[:,1:]*signs>0
    sat=((~u|v)&(u|~v)).all(1)&(y[:,0]==pin[:,0])
    assert t.equal(sat,(y==target).all(1))
    return int(sat.sum())

class Implicit(t.autograd.Function):
    @staticmethod
    def forward(ctx,A,b):
        z=t.linalg.solve_ex(A,b)[0]
        ctx.save_for_backward(A,z)
        return z
    @staticmethod
    def backward(ctx,grad):
        A,z=ctx.saved_tensors
        adj=t.linalg.solve_ex(A.mT,grad)[0]
        return -adj@z.mT,adj

def proximal(A,b,K,alpha=1.):
    # phi = 0. Solve (I+alpha*A) z_next = z + alpha*b
    inv=t.linalg.inv_ex(t.eye(A.size(-1),device=A.device,dtype=A.dtype)+alpha*A)[0]
    z=t.zeros_like(b)
    source=alpha*b
    for _ in range(K): z=inv@(z+source)
    return z

def checks():
    I=t.eye(2,device=D,dtype=t.double)
    J=t.tensor([[0.,-1.],[1.,0.]],device=D,dtype=t.double)
    A=I+9*J
    z=I[:,0:1]
    naive=[1.]
    safe=[1.]
    for k in range(1,65):
        naive.append(t.linalg.matrix_power(I-.1*A,k)[:,0].norm().item())
        safe.append(
                    t.linalg.matrix_power(t.linalg.inv(I+.1*A),k)[:,0].norm().item())
    # Run the same proximal implementation with a nonzero fixed point as well.
    residual=(A@proximal(A,z,64,.1)-z).norm().item()
    def parts(x):
        return A+x[2]*J+x[3]*I,x[:2,None]
    x=t.tensor([1.,-2.,.1,.2],device=D,dtype=t.double)
    Jimp=t.autograd.functional.jacobian(lambda v:Implicit.apply(*parts(v)).flatten(),x)
    M,b=parts(x)
    star=t.linalg.solve(M,b)
    T=lambda w,v:t.linalg.solve(I+.1*parts(v)[0],w+.1*parts(v)[1])
    Tz,Tp=t.autograd.functional.jacobian(T,(star,x))
    plus=t.linalg.solve(I-Tz.reshape(2,2),Tp.reshape(2,4))
    E=t.eye(4,dtype=x.dtype,device=D)*1e-5
    fd=t.cat([(t.linalg.solve(*parts(x+h))-t.linalg.solve(*parts(x-h)))/2e-5 for h in E],1)
    return dict(naive64=naive[-1],safe64=safe[-1],residual=residual,
        ratio_err=max(abs((naive[j+1]/naive[j])**2-1.62) for j in range(64)),
        bad_steps=sum(not (0<y<x) for x,y in zip(safe,safe[1:])),
        plus=plus.tolist(),fd=fd.tolist(),grad_error=max((fd-plus).abs().max().item(),(fd-Jimp).abs().max().item()),
        wrong_sign_error=(fd+plus).abs().max().item())

class Eq(nn.Module):
    m=.01
    def __init__(self):
        super().__init__()
        self.coeff=nn.Parameter(t.tensor([1.2,.02]))
        self.encoder=nn.Sequential(nn.Linear(2,64),nn.Tanh(),nn.Linear(64,64))
        self.decoder=nn.Sequential(nn.Linear(64,64,bias=False),nn.Tanh(),nn.Linear(64,1,bias=False))
    def system(self,feat,H):
        deg=feat[:,:,1]
        lap=t.diag_embed(deg)-H
        S=H*(deg[:,:,None]-deg[:,None,:])
        A=self.m*t.eye(H.size(1),device=H.device)+F.softplus(self.coeff[0])*lap+self.coeff[1]*S
        return A,feat[:,:,:1]*self.encoder(feat[:,:,1:])
    def forward(self,feat,H,K=64,details=False):
        A,b=self.system(feat,H)
        z=Implicit.apply(A,b) if K is None else proximal(A,b,K)
        y=self.decoder(z).squeeze(-1)
        return (y,A,z,b) if details else y

class Fixed(nn.Module):
    def __init__(self):
        super().__init__()
        self.embed=nn.Linear(3,16)
        self.blocks=nn.ModuleList(nn.TransformerEncoderLayer(16,2,30,dropout=0.,batch_first=True,norm_first=True) for _ in range(4))
        self.head=nn.Linear(16,1)
    def forward(self,feat,H):
        h=self.embed(feat)
        # Two sign-specific attention heads with self loops.
        selfloop=t.eye(H.size(1),device=H.device,dtype=t.bool)
        mask=~(t.stack([H>0,H<0],1)|selfloop).flatten(0,1)
        for block in self.blocks: h=block(h,src_mask=mask)
        return self.head(h).squeeze(-1)

def trial(seed,steps=500):
    setup(seed)
    eq=Eq().to(D)
    tr=Fixed().to(D)
    size=sum(p.numel()*p.element_size() for p in eq.parameters())
    assert size<=4194304 and abs(params(eq)/params(tr)-1)<.03
    opts=[t.optim.AdamW(m.parameters(),lr=.002,fused=not cpu) for m in (eq,tr)]
    losses=[]
    for j in range(steps):
        inputs,y,order,_=family(12,128)
        target=(y.scatter(1,order,y)>0).float()
        for m,opt in zip((eq,tr),opts):
            opt.zero_grad(set_to_none=True)
            if m is eq:
                loss=sum(F.binary_cross_entropy_with_logits(eq(*inputs,K),target) for K in (12,None))*.5
            else: loss=F.binary_cross_entropy_with_logits(tr(*inputs),target)
            loss.backward()
            nn.utils.clip_grad_norm_(m.parameters(),1.)
            opt.step()
            if j in (0,steps-1): losses.append(float(loss.detach()))
    tr.eval()
    eq.eval()
    with t.no_grad():
        for n in (12,24,32):
            totals={k:0 for k in ('transformer','16','32','64','implicit')}
            residual={k:0. for k in list(totals)[1:]}
            smallest=1.
            for j in range(16):
                case=family(n,128)
                inp=case[0]
                totals['transformer']+=solved(tr(*inp),case)
                for K in (16,32,64,None):
                    name=str(K) if K else 'implicit'
                    score,A,z,b=eq(*inp,K,True)
                    assert t.isfinite(score).all()
                    totals[name]+=solved(score,case)
                    residual[name]=max(residual[name],(A@z-b).norm(dim=(1,2)).max().item())
                smallest=min(smallest,t.linalg.eigvalsh((A+A.mT).double()*.5).min().item())
            funcs={'transformer':lambda:tr(*inp),**{str(k):lambda k=k:eq(*inp,k) for k in (16,32,64)}}
            ms=race(funcs)
            emit('C',seed=seed,nvar=n,n=2048,params=[params(eq),params(tr)],weight_bytes=size,steps=steps,
                 loss=losses,correct=totals,min_eig=smallest,max_residual=residual,ms=ms,batch=128)
        for n,b in [(32,64),(2048,1)]:
            inp=family(n,b)[0]
            funcs={'transformer':lambda:tr(*inp),**{str(k):lambda k=k:eq(*inp,k) for k in (16,32,64)}}
            ms=race(funcs)
            logical={}
            for k,fn in funcs.items():
                with Traffic() as m: fn()
                logical[k]=[m.read,m.write]
            emit('traffic',seed=seed,nvar=n,batch=b,logical_bytes=logical,ms=ms)
