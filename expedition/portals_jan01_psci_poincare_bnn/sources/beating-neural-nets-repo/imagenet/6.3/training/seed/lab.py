import sample as s
from vision import *
import time,os,sys,resource
t.set_grad_enabled(False)
t.manual_seed(0)
t.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
def setup():
    global rows,pix
    rows=np.load('order.npy')
    pix=np.memmap('pix',dtype='u1',mode='c',shape=(len(rows),288,288,3))
def tick():
    t.cuda.synchronize()
    return time.perf_counter()
def span(a):
    return round(tick()-a,3)

def gather(n,cfg,count=128,start=16000,fn=local):
    # Each picture has equal sampling weight
    hs=[];cs=[];ps=[]
    for r in range(start,start+n,64):
        z=t.from_numpy(pix[r:min(start+n,r+64)]).cuda()
        h,c,p=fn(z,cfg)
        j=t.randint(h.size(1),(len(z),count),device=z.device)
        i=t.arange(len(z),device=z.device)[:,None]
        hs.append(h[i,j].reshape(-1,h.size(2)))
        cs.append(c[i,j].reshape(-1,4,3))
        ps.append(p[j].reshape(-1,p.size(1)))
    return t.cat(hs),t.cat(cs),t.cat(ps)

def makepc(h,k,exp=.5):
    mean=h.mean(0)
    u=h-mean
    val,v=t.linalg.eigh(u.T@u/len(u))
    pc=v[:,-k:]/(val[-k:].clamp_min(1.e-7)**exp)
    return dict(pc=pc.half(),pcbias=-(mean@pc))

def fitmix(x,k,clamp=.14,iters=15):
    # Euclidean Lloyd then diagonal GMM EM.
    n,d=x.shape
    def update(mu,var,prior):
        A=t.cat((mu/var,-.5/var),1)
        bias=prior.log()-.5*(mu.square()/var+var.log()).sum(1)
        return dict(mu=mu,inv=var.rsqrt(),prior=prior[:,None],
                    coef=A.T.contiguous().half(),bias=bias)
    mu=x[t.randperm(n,device=x.device)[:k]]
    for j in range(9):
        sumx=0.
        num=0.
        for u in x.split(131072):
            idx=((u.half()@mu.T.half()).float()-.5*mu.square().sum(1)).argmax(1)
            label=t.zeros(len(u),k,device=u.device).scatter_(1,idx[:,None],1.)
            sumx=sumx+label.T@u
            num=num+label.sum(0)[:,None]
        mu=t.where(num>10,sumx/num,mu)
    model=update(mu,t.ones_like(mu)*.6,t.full((k,),1/k,device=x.device))
    for j in range(iters):
        a=0.;b=0.
        for u in x.split(65536):
            w=posterior(u,model)
            a=a+w.sum(0)
            b=b+w.T@t.cat([u,u.square()],1)
        m,v=(b/a.clamp_min_(1)[:,None]).chunk(2,1)
        model=update(m,(v-m.square()).clamp_min_(clamp),a/a.sum())
    print('mix minmax',model['prior'].amin().item(),model['prior'].amax().item())
    return model

def dictionary(cfg,n=4096,count=128):
    h,col,p=gather(n,cfg,count)
    extra=more(col[None],p,cfg)[0]
    d=makepc(h,cfg['dim'])
    norm=extra.std(0).clamp_min(.2) if extra.size(-1) else extra[0]
    d.update(offset=extra.mean(0),scale=cfg.get('escale',.9)/norm)
    z=project(h,extra,d)
    d.update(fitmix(z,cfg['k']))
    return d

def extract(ims,cfg,d,mode=0,batch=48,func=encode):
    xs=[]
    t0=tick()
    for j,rgb in enumerate(ims.split(batch)):
        x=func(rgb,cfg,d,mode)
        xs.append(power(x).half())
        if j in [63,255]: print('speed',len(xs)*batch/span(t0))
    return t.cat(xs)

def gram(x):
    # Half input, fp32 GEMM accumulation and output.
    return t.mm(x.T,x,out_dtype=t.float32)

def chol(x,ridge):
    g=gram(x)
    g.diagonal().add_(ridge)
    return t.linalg.cholesky(g)
def targets(y):
    return t.zeros(len(y),1000,device=y.device).scatter_(1,y[:,None],1.)
def solve(x,y,ridge=2):
    a=chol(x,ridge)
    w=t.cholesky_solve(targets(y).T.mm(x.float()).T.contiguous(),a)
    return w,a

def conditional(x,y,q,scores,L,ncl,groups=4):
    # Conditional mixture around the class mean, using fit-only clusters.
    ids=y.argsort().reshape(1000,ncl)
    z=x[ids]
    b,d=len(q),q.size(1)
    means=z[:,:groups,:]
    for i in range(6):
        dist=(z@means.mT).float()-.5*means.float().square().sum(2).unsqueeze(1)
        g=dist.argmax(2)
        label=t.zeros((1000,ncl,groups),device=z.device).scatter_(2,g[:,:,None],1.)
        cnt=label.sum(1)
        means=((label.mT.half()@z).float()/cnt.clamp_min(1)[:,:,None]).half()
    rel=t.cholesky_solve(q.float().T,L).T
    sim=t.mm(rel.half(),means.flatten(0,1).T,out_dtype=t.float32).view(b,1000,groups)
    # Smaller modes shrink more. Query-dependent log density under a shared
    # spherical scatter in whitened coordinates. Compare changes to a single mean.
    prior=cnt/ncl
    delta=(sim*ncl-scores[:,:,None])*(cnt/(cnt+10)).sqrt()[None]
    sig=scores.std(1,keepdim=True)
    delta=delta/sig[:,:,None].clamp_min(1e-6)
    for k in (.15,.4,1.):
        boost=t.logsumexp(prior.log()[None]+k*delta,dim=-1)/k
        yield 'modes'+str(k),scores+sig*boost

def rerank(scores,new,n=25):
    threshold=scores.topk(n).values[:,[-1]]
    return new.masked_fill(scores<threshold,-t.inf)
def pred(v): return v.topk(5).indices.cpu().numpy()
def standard(x,q):
    mu=x.float().mean(0)
    return unit(x.float()-mu).half(),unit(q.float()-mu).half()
def test():
    setup()
    t0=tick()
    rgb=t.from_numpy(pix[16000:80000]).cuda()
    z=t.cat([rgb,t.from_numpy(pix[:4000]).cuda()])
    y=t.tensor(s.y[rows[16000:80000]],device='cuda')
    testrows=rows[:4000]
    p=np.load('base.npz')
    assert np.array_equal(p['row'],testrows)
    print('load',span(t0))
    out={'row':testrows,'start':p['top5']}
    for name,color,pos,dim,mode in [('shape',0,0,64,0),('joint',1,1,46,0),('focus',1,1,46,1),('layout',0,1,61,0)]:
        cfg=dict(k=128,dim=dim,color=color,position=pos,sizes=(256,180,128,92,64),cell=4)
        t.manual_seed(0)
        tt=tick()
        if not mode:
            d=dictionary(cfg)
        print('dict',name,span(tt))
        stamp=tick()
        data=extract(z,cfg,d,mode)
        print('features',data.shape,'sec',span(stamp))
        print("nonfinite", (~data.isfinite().all(1)).nonzero()[:20].flatten().tolist())
        x,q=standard(data[:64000],data[64000:])
        stamp=tick()
        w,L=solve(x,y,3)
        sc=q.float()@w
        pp=pred(sc)
        print('solve',span(stamp),'gpu GB',t.cuda.max_memory_allocated()/1.e9)
        ref=out.get('joint',out.get('shape',out['start'])) if name in ('layout','focus') else out.get('shape',out['start'])
        s.score(pp,testrows,ref,name)
        out[name]=pp
        if name in ('shape','joint'):
            for suf,v in conditional(x,y,q,sc,L,64):
                p2=pred(rerank(sc,v))
                out[name+suf]=p2
                s.score(p2,testrows,pp,name+suf)
        np.savez('early.npz',**out)
        print('elapsed',span(t0))
if __name__=='__main__': test()
