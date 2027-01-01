"""Restricted class-specific scatter in positive and false-response directions."""
from compete import *

def reduce_by(x,y):
    # Sum over items with same class, deterministic for a fixed input.
    order=y.argsort(stable=True)
    counts=t.bincount(y,minlength=1000)
    return t.segment_reduce(x[order],"sum",lengths=counts)
def normal(x,y,center=True,prior=()):
    if center:
        x=x-(reduce_by(x,y)/t.bincount(y,minlength=1000).clamp_min(1))[y]
    for q in prior:
        x=x-q*reduce_by(x*q,y)[y]
    return x*(reduce_by(x*x,y).clamp_min(1.e-12).rsqrt())[y]
def moments(z,y,cnt,kind):
    # Each class has an orthonormal basis over its own samples.
    own=z.gather(1,y[:,None]).flatten()
    a,idx=rivals(z,y,12)
    if kind=='strata':
        b,c=strata(z,y,cnt)
        p=[(v-(n/cnt)[y])/n.sqrt()[y] for v,n in zip(b.T,c)]
    else:
        u=normal(own,y)
        v=normal(u*u,y,prior=[u])
        r=normal(u**3,y,prior=[u,v])
        p=[u,v,r]
        if kind=='cross':
            w=normal(a[:,0],y,prior=p)
            p.extend([w,normal(w*u,y,prior=p+[w])])
    return t.stack(p,1),a,idx

def grouped(i,cache,mu,p,h):
    off=len(cache[0][1]) if i else 0
    y=cache[i][1]
    out=t.zeros(len(mu),1000*(p.size(1)+len(h)),device='cuda')
    hp=[(idx.to(i),v.to(i)) for idx,v in h]
    for j,x in each(i,cache,mu):
        g=lab.targets(y[j:j+len(x)])
        l=slice(off+j,off+j+len(x))
        pos=(p[l,:,None].to(i)*g[:,None,:]).flatten(1)
        lablist=[pos]+[t.zeros_like(g).scatter_(1,idx[l],a[l]) for idx,a in hp]
        m=t.cat(lablist,1)
        for k in range(0,m.size(1),2000):
            # Keep small conditional weights away from the subnormal range.
            out[:,k:k+2000].add_(mult(x.T,(m[:,k:k+2000]*16).half()),alpha=1/16)
    return out

def hard_measure(idx,val,k,exponent=0,offset=0):
    j=idx[:,offset:k].contiguous()
    if exponent:
        a=(val[:,offset:k]-2.5).clamp_min(.25)**exponent
    else:a=t.ones_like(j,dtype=t.float32)
    return j,normal(a.flatten(),j.flatten(),center=False).view_as(a)
def mean_part(j,a,y,cnt):
    M=t.zeros((1000,1000),device=y.device)
    # Reduce the class-to-class assignment matrix by destination in fixed order.
    for start in range(0,len(j),32768):
        it=slice(start,start+32768)
        g=lab.targets(y[it])
        h=t.zeros_like(g).scatter_(1,j[it],a[it])
        M+=mult(g.T.half(),(h*16).half())/16
    return M/cnt[:,None]
def allparts(cache,mu,y,cnt,U,S,w0,p,hs,beta=.65):
    h=total(grouped,cache,mu,p,hs)
    log('restricted directions',p.shape,len(hs))
    Q=list(h.split(1000,1))
    V=[correction(U,r,w0,S,cnt,beta) for r in Q]
    log("solved")
    return Q,V

def test():
    cache,mu,y,cnt,q=trainset()
    U,S,w0=system(cache,mu,cnt,load="axis")
    score=allscore(cache,mu,[w0])[:,0]
    p,a,idx=moments(score,y,cnt,'cross')
    b=moments(score,y,cnt,'strata')[0]
    hs=[hard_measure(idx,a,k) for k in [2,1,6,12]]
    hs.append(hard_measure(idx,a,12,2))
    hs.append(hard_measure(idx,a,8,0,2))
    del score
    Q,V=allparts(cache,mu,y,cnt,U,S,w0,t.cat((b,p),1),hs)
    ref=np.load('pair_joint6x5.npz')['after']
    shift=[mean_part(j,u,y,cnt) for j,u in hs]
    MQ=[S@x for x in shift]
    MV=[w0@x for x in shift]
    log("aggregates saved in memory")
    def make(main,other=[],center=0.,strength=150.):
        qs=[Q[i] for i in main]
        vs=[V[i] for i in main]
        regs=[strength]*len(main)
        for k,g in other:
            qs.append(Q[11+k]-center*MQ[k])
            vs.append(V[11+k]-center*MV[k])
            regs.append(g)
        return constrained(w0,qs,vs,regs)[0]
    def cases():
        for name,ids in [('six',range(6)),('one',[6]),('three',[6,7,8]),('five',range(6,11))]:
            for center in (0.,1.):
                yield 'reg'+name+str(int(center)),make(ids,[(0,5)],center)
        for st in (12.,45.,500.):
            yield 'regpen'+str(int(st)),make([6,7,8],[(0,5)],1.,st)
        for nk in [1,2,3,4]:
            for center in (0.,1.):
                yield 'neg'+str(nk)+'m'+str(int(center)),make(range(6),[(nk,5)],center)
        for center in (0.,1.):
            for g,r in [(5,2),(10,4),(8,0)]:
                h=[(0,g)]+([(5,r)] if r else [])
                yield 'twotier'+str(int(center))+'x'+str(g),make(range(6),h,center)
    cand={}
    # Run in small groups. The only outputs here are paired rankings.
    for name,w in cases():
        cand[name]=w
        if len(cand)==3:
            judge(q,cache,mu,y,cand,ref)
            cand.clear()
    if cand:judge(q,cache,mu,y,cand,ref)
    log('done',t.cuda.max_memory_allocated()/1.e9)
if __name__=='__main__':test()
