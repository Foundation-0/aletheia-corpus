"""Shared fit-only discriminant calculations. Cache the unmodified factor for probes."""
from common import *
import blocked, support, lab, post
from concurrent.futures import ThreadPoolExecutor

def mult(x,w):
    return t.mm(x,w,out_dtype=t.float32)
def both(fn,*args):
    return fit.dual(fn,*args)
def total(fn,*args):
    a,b=both(fn,*args)
    return a.add_(b.to(0))
def each(i,cache,mu):
    x=cache[i][0]
    mu=mu.to(i)
    for j in range(0,len(x),8192):
        yield j,fit.unitblocks(x[j:j+8192].cuda(),mu)
def read(i,xs,rows,final):
    x=xs[i] if (i or final) else xs[i][16000:]
    if i and final:
        # Keep the first chunk mapped. Assemble this half including the new rows.
        x=t.cat((x,xs[2]),0)
    off=(len(xs[0])-(0 if final else 16000)) if i else 0
    a=t.tensor(s.y[rows[off:off+len(x)]],device='cuda')
    assert len(a)==len(x)
    u=t.zeros(x.size(1),device='cuda')
    for q in x.split(8192):
        u+=q.cuda().sum(0,dtype=t.float32)
    log('loaded',i,len(x))
    return x,a,u,len(rows)
def trainset(final=False,name="detail",d=D,n=None):
    rows=full_order(final)
    if n:rows=rows[:n]
    xs=arrays(final,name,d,len(rows)+16000 if not final else None)
    cache=both(read,xs,rows,final)
    mu=(cache[0][2]+cache[1][2].to(0))/len(rows)
    y=t.cat([b[1].to(0) for b in cache])
    cnt=t.bincount(y,minlength=1000).float()
    assert np.array_equal(y.cpu().numpy(),s.y[rows]) and cnt.min()>0
    assert np.array_equal(cnt.cpu().numpy(),np.bincount(s.y[rows],minlength=1000))
    assert mu.isfinite().all()
    q=None if final else fit.unitblocks(xs[0][:16000].cuda(),mu)
    return cache,mu,y,cnt,q
def save_tri(U,S,name):
    for j,x in enumerate(U):
        x.cpu().numpy().tofile(name+str(j)+'.bin')
    S.cpu().numpy().tofile(name+'S.bin')
    log('saved factor',name)
def load_tri(d,name):
    U=[]
    for j,h in enumerate(range(0,d,blocked.B)):
        u=d-h
        f=name+str(j)+'.bin'
        z=t.from_numpy(np.memmap(f,mode='c',dtype='f4',shape=(min(u,blocked.B),u))).to(j%2)
        assert z.numel()*4==os.path.getsize(f)
        U.append(z)
    S=t.from_numpy(np.fromfile(name+'S.bin',dtype='f4').reshape(d,1000)).cuda()
    log('read factor',name)
    return U,S
def system(cache,mu,cnt,lam=4.,beta=.65,save='',load=''):
    if load:
        U,S=load_tri(len(mu),load)
    else:
        parts=both(blocked.strips,cache,mu)
        G,S=blocked.combine(parts)
        del parts
        blocked.sync()
        t.cuda.empty_cache()
        log('gram merged')
        U=blocked.factor(G,mu.new_full((len(mu),),lam))
        if save:save_tri(U,S,save)
    base=blocked.solve(U,S)
    rel=blocked.residual(U,base,S)
    log('base residual',rel)
    assert rel<.001
    return U,S,fit.adjust(base,S,cnt,beta)
def correction(U,h,w0,S,cnt,beta=.65):
    return support.adjust_center(w0,S,cnt,beta,blocked.solve(U,h))
def responses(i,cache,mu,weights):
    w=t.cat([z.to(i,dtype=t.float16) for z in weights],1)
    out=[]
    for j,x in each(i,cache,mu):
        out.append(mult(x,w).view(len(x),-1,1000))
    return t.cat(out)
def allscore(cache,mu,ws):
    a,b=both(responses,cache,mu,ws)
    z=t.cat([a,b.to(0)])
    assert z.isfinite().all()
    log("fit responses",len(ws))
    return z
def radius(z,y):
    v=z.scatter(1,y[:,None],0.)
    return v.std(0)
def cal(z,y,sd,p=1.75,k=5,scale=.5,ete=1.5):
    z=z/sd**p
    z.scatter_(1,y[:,None],-t.inf)
    a=z.topk(k).indices
    _,pop=post.table(post.matrix(y,a,1),2.)
    g,_=post.table(post.matrix(y,a,k),2.)
    return dict(freq=scale*pop.clamp_min(.03).log(),table=((g-g.T)*8).round().clamp(-127,127).to(t.int8),eta=z.new_tensor(ete/144))
def predict(z,sd,y,devz,p=1.75):
    par=cal(z,y,sd,p)
    return orig.adjust(devz/sd**p,par)
def strata(z,y,cnt,groups=6):
    score=z.gather(1,y[:,None]).flatten()
    bucket=(support.order(score,y,cnt)*groups).long().clamp_max_(groups-1)
    bins=t.arange(groups,device=z.device)
    coeff=(bucket[:,None]==bins[None]).float()
    counts=t.bincount(bucket*1000+y,minlength=groups*1000).float().view(groups,1000)
    assert counts.min()>0
    return coeff,counts
def restrict(U,S,w0,cnt,h,cts,gamma=150.,beta=.65):
    R=[];V=[]
    for a,c in zip(h.split(1000,dim=1),cts):
        r=(a-S*(c/cnt)[None])/c.sqrt()[None]
        R.append(r)
        V.append(correction(U,r,w0,S,cnt,beta))
    gram=t.stack([t.stack([(r*v).sum(0) for v in V],1) for r in R],1)
    gram=.5*(gram+gram.mT)
    rhs=t.stack([(r*w0).sum(0) for r in R],1).unsqueeze(-1)
    weights=t.linalg.solve(gram+t.eye(len(R),device=gram.device)/gamma,rhs).squeeze(-1)
    w=w0.clone()
    for g,v in enumerate(V):w.addcmul_(v,weights[:,g][None,:],value=-1.)
    log('restricted',len(R))
    return w
def negs(i,cache,mu,coeffs,neg):
    # Group sums of selected confusers. We also need sufficient statistics of positives.
    d=len(mu)
    a=t.zeros(d,coeffs.size(1)*1000,device='cuda')
    off=len(cache[0][1]) if i else 0
    labels=cache[i][1]
    b=t.zeros(d,3000,device='cuda')
    for j,x in each(i,cache,mu):
        l=slice(off+j,off+j+len(x))
        g=lab.targets(labels[j:j+len(x)])
        mark=(g[:,None,:]*coeffs[l,:,None].to(i)).flatten(1)
        v,idx=neg[0][l].to(i),neg[1][l].to(i)
        short=t.zeros_like(g).scatter_(1,idx[:,:2],.5)
        wide=t.zeros_like(g).scatter_(1,idx,1/idx.size(1))
        sharp=t.zeros_like(g).scatter_(1,idx,(v-3).clamp_min(0.)**2/40)
        for k in range(0,mark.size(1),2000):
            a[:,k:k+2000].add_(mult(x.T,mark[:,k:k+2000].half()))
        b.add_(mult(x.T,t.cat((short,wide,sharp),1).half()))
    return a,b
def pack(w,U):
    bits,(mag,scale)=blocked.pack2(w,U,1.15,local=True)
    info={'packed':bits,'scale':scale}
    f=orig.expand(info)
    return f.T*mag.half(),(info,mag)

def probe():
    cache,mu,y,cnt,q=trainset()
    log('mean error against starter',float((mu-seedstate('cuda')[2]['center']).abs().max()))
    U,S,w0=system(cache,mu,cnt,save='axis')
    z=allscore(cache,mu,[w0])[:,0]
    sd=radius(z,y)
    coeff,cts=strata(z,y,cnt)
    neg=(z/sd**1.25).scatter_(1,y[:,None],-t.inf)
    neg=neg/neg.masked_fill(neg==-t.inf,0).std(1,keepdim=True)
    groups=both(negs,cache,mu,coeff,neg.topk(24))
    a,b=[groups[0][j].add_(groups[1][j].to(0)) for j in range(2)]
    del groups,neg
    log("groups")
    w=restrict(U,S,w0,cnt,a,cts)
    del a
    w.cpu().numpy().tofile('axisW.bin')
    ww,info=pack(w,U)
    log("baseline packed")
    starter=np.load("starter.npz")["top5"]
    plain=ranks(predict(z,sd,y,mult(q,w0.half())))
    pair("axisplain",starter,plain)
    f=allscore(cache,mu,[w,ww])
    std=radius(f[:,0],y)
    fp=ranks(predict(f[:,0],std,y,mult(q,w.half())))
    pair('axisfp',starter,fp,detail=True)
    pp=ranks(predict(f[:,1],std,y,mult(q,ww)))
    pair('axisquant',fp,pp)
    del f
    log('frozen comparison')
    for name,u in zip(['two','wide','tail'],b.split(1000,1)):
        v=correction(U,u,w0,S,cnt)
        # Compare both signs. If the negative profile mostly captures informative
        # shared variation, pushing away from it may make the decision worse.
        v*=w.norm(dim=0)/v.norm(dim=0)
        rho=((v*w).sum(0)/w.square().sum(0)).mean().item()
        log("cos",name,rho)
        tval=allscore(cache,mu,[w,v])
        for val in [-.25,-.1,.1,.25]:
            score=tval[:,0]+val*tval[:,1]
            sig=radius(score,y)
            devz=mult(q,(w+val*v).half())
            pair("axis"+name+str(val),fp,predict(score,sig,y,devz))
        del tval
    log('end',t.cuda.max_memory_allocated()/1e9)
if __name__=='__main__':probe()
