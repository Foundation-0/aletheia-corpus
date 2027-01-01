from joint import *
from concurrent.futures import ThreadPoolExecutor

def eig(M):
    u=M.contiguous().cpu().numpy()
    v=np.empty((len(u),u.shape[1]),dtype='f')
    R=np.empty_like(u)
    def f(i):
        v[i],R[i]=np.linalg.eigh(u[i])
    with ThreadPoolExecutor(max_workers=32) as p:
        list(p.map(f,range(len(u))))
    return t.from_numpy(v).to(M.device),t.from_numpy(R).to(M.device)
def estimate(raw,floor=.5,metric=.0):
    ids,u,v,P,Q=raw
    C=.5*(P+Q)
    s=(C.diagonal(dim1=1,dim2=2).clamp_min(.05)+floor).rsqrt()
    def precision(X):
        val,V=eig(X*s[:,:,None]*s[:,None,:])
        val=val.clamp_min(1.)
        return (V/val[:,None,:])@V.mT,val.log().sum(1)
    A,l=precision(P)
    B,r=precision(Q)
    delta=.5*(u-v)*s
    E=(B-A)*.5
    slope=((A+B)@delta[:,:,None]).squeeze(-1)
    offset=.5*(r-l)+(delta[:,:,None]*(E@delta[:,:,None])).sum((1,2))
    C=C*s[:,:,None]*s[:,None,:]
    base=(ids,s,C,E,(u+v)*.5,slope,offset)
    return base
def coords(base,metric):
    ids,s,C,E,center,slope,offset=base
    if metric is None:val,vec=eig(E)
    else:
        X=C.clone()
        X.diagonal(dim1=1,dim2=2).add_(metric)
        L=t.linalg.cholesky(X)
        val,V=eig(L.mT@E@L)
        vec=t.linalg.solve_triangular(L.mT,V,upper=True)
    return ids,s,C,E,val,vec,center,slope,offset
def quant(result,rank,bits=8):
    ids,s,C,E,val,V,center,slope,offset=result
    jj=val.abs().topk(rank).indices
    eigv=val.gather(1,jj)
    U=V.gather(2,jj[:,None,:].expand(-1,V.size(1),-1))
    leftover=E-(U*eigv[:,None])@U.mT
    offset=offset+(C*leftover).sum((1,2))
    W=U*s[:,:,None]
    b=slope*s
    if bits==8:
        peak=W.abs().amax(1).clamp_min(1.e-6)/127.
        code=(W/peak[:,None]).round().clamp_(-127,127).to(t.int8)
    else:
        levels=(1<<bits)//2
        peak=W.square().mean(1).sqrt().clamp_min(1e-7)*({4:.43,3:.72,2:1.25}[bits])
        for _ in range(4):
            q=(W/peak[:,None]).floor().clamp_(-levels,levels-1)+.5
            peak=(q*W).sum(1)/q.square().sum(1)
        code=q
        # Preserve mean quadratic contribution after quantization.
        appr=q*peak[:,None]/s[:,:,None]
        diff=(U*eigv[:,None])@U.mT-(appr*eigv[:,None])@appr.mT
        offset=offset+(C*diff).sum((1,2))
    step=eigv*peak.square()
    projected=(code.float()*center[:,:,None]).sum(1)
    intercept=offset+(step*projected.square()).sum(1)-(b*center).sum(1)
    b=b-2*(code.float()*(step*projected)[:,None]).sum(2)
    return dict(other=ids.short(),linear=b.half(),offset=intercept,directions=code,coeff=step)
def measure():
    z,h=data()
    sd,y=z['sd'],z['y']
    v=norm(z['devx']/sd**1.35)
    u=(z['x']+z['b'])/sd**1.35
    u.scatter_(1,y[:,None],0.)
    u=norm(u)
    ref=np.load('pair_two.npz')['after']
    best=None;allp={}
    for width in [192,128,256]:
        raw,f=stats(u,y,width,4,4.,False,True)
        base=estimate(raw)
        log('base',width)
        for metric in [None,.15]:
            ans=coords(base,metric)
            r=(2000-4*(width-192))//width
            for rank,bits in [(r,8),(2*r,4),(4*r,2),(4*r,4),(width,8)]:
                par=quant(ans,rank,bits)
                eff=t.cat([m.score_ratio(a,par,4.) for a in v.split(512)])
                for g in [.25,.3,.4]:
                    key=f'w{width}m{metric}r{rank}b{bits}g{g}'
                    pred=ranks(v-.5*f+g*eff)
                    allp[key]=pred
                    if g==.3:s.score(pred,dev,ref,key)
                    count=(int((pred[:,0]==s.y[dev]).sum()),int((pred==s.y[dev,None]).any(1).sum()))
                    if (rank*bits<=r*8) and (best is None or count>best[0]):best=count,key,pred
            log('time',width,metric)
        np.savez_compressed('metrics.npz',row=dev,**allp)
    log('best',best[:2])
    pair('metric',ref,best[2],detail=True)
if __name__=='__main__':measure()
