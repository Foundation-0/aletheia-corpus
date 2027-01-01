"""Test the cost of allocating fewer bits to a coefficient at fixed observations."""
import sys,time
import numpy as np
import torch as t
import lab as l, fit, model, sample as s
from lab import tick,span
from post import table,condition
t.set_grad_enabled(False)
def levels(u,kind):
    if kind=='4':return (u*(7/2.9)).round().clamp(-7.,7.)*(2.9/7)
    if kind=='3':return (u*1.6).floor().clamp_(-4,3).add_(.5)/1.6
    if kind=='sym':return (u*1.55).round().clamp_(-3.,3.)/1.55
    if kind=='2':return (u*1.).floor().clamp_(-2,1).add_(.5)
    if kind=='non':
        x=u.abs()
        return u.sign()*(.245+(x>.50)*.51+(x>1.045)*.585+(x>1.745)*.81)
    raise ValueError(kind)

def shape(w,L,kind,block=1024):
    sd=w.square().mean(0).sqrt()
    if not block:return sd*levels(w/sd,kind)
    # Minimize ||L.T @ (w - wq)|| in reverse block order.
    rhs=t.zeros_like(w)
    a=t.empty_like(w)
    for j in reversed(range(0,len(w),block)):
        sl=slice(j,j+block)
        delta=t.linalg.solve_triangular(L[sl,sl].T,rhs[sl],upper=True)
        a[sl]=levels((w[sl]+delta)/sd,kind)*sd
        if j:
            rhs[:j].addmm_(L[sl,:j].T,w[sl]-a[sl])
    return a
def sample(i,cache,mu,weights):
    x,y,_,_=cache[i]
    W=t.cat([w.to(i,dtype=t.float16) for w in weights],1)
    total=t.zeros((len(weights),1000),device=x.device,dtype=t.float64)
    sq=t.zeros_like(total)
    tops=[]
    for k in range(0,len(x),4096):
        z=fit.unitblocks(x[k:k+4096],mu.to(i))
        f=t.mm(z,W,out_dtype=t.float32).view(len(z),len(weights),1000)
        a=y[k:k+len(z),None,None].expand(-1,len(weights),1)
        f.scatter_(2,a,0.)
        total+=f.sum(0)
        sq+=f.square().sum(0)
    return total,sq
def freq(i,cache,mu,weights):
    x,y,_,_=cache[i]
    W=t.cat([w.to(i,dtype=t.float16) for w in weights],1)
    top=[]
    for k in range(0,len(x),4096):
        z=fit.unitblocks(x[k:k+4096],mu.to(i))
        f=t.mm(z,W,out_dtype=t.float32).view(len(z),len(weights),1000)
        a=y[k:k+len(z),None,None].expand(-1,len(weights),1)
        f.scatter_(2,a,-t.inf)
        top.append(f.argmax(2))
    return t.cat(top)
def run(name,tag,r,beta):
    ts=tick()
    cache=fit.dual(fit.read,name,False)
    n=cache[0][3]
    mu=(cache[0][2]+cache[1][2].to(0))/n
    y=t.cat([h[1].to(0) for h in cache])
    m=t.bincount(y).float()
    qraw=t.from_numpy(np.memmap(name+'0.i8',mode='c',dtype='i1',shape=(16000,len(mu)))).cuda()
    q=fit.unitblocks(qraw,mu)
    print('load',span(ts))
    grams=fit.dual(fit.gram,cache,mu)
    L,S=fit.merge(grams,False)
    del grams,qraw
    t.cuda.empty_cache()
    print('merged',span(ts))
    w=fit.adjust(fit.solve(L,S,r),S,m,beta)
    candidates={'exact':w}
    for kind in ['4','3','non','sym','2']:
        for block in [0,1024]:
            W=shape(w,L,kind,block)
            key=kind+'q'+str(block)
            candidates[key]=W
            print(key,'time',span(ts),'rel error',round(((w-W).norm()/w.norm()).item(),4))
    del L
    row=fit.order[:16000]
    out={'row':row}
    def save(key,sc,ref='4q0'):
        v=l.pred(sc)
        s.score(v,row,out.get(ref),key)
        out[key]=v
    # For each quantization compare fixed calibration and a calibration after packing.
    names=list(candidates)
    ws=list(candidates.values())
    vals=fit.dual(sample,cache,mu,ws)
    a,b=[vals[0][i]+vals[1][i].to(0) for i in range(2)]
    sigma=((b-a.square()/n)/(n-1)).sqrt().float()
    ww=[W/sigma[0]**1.25 for W in ws]
    tops=t.cat([a.to(0) for a in fit.dual(freq,cache,mu,ww)])
    for i,key in enumerate(names):
        a=t.mm(q,ws[i].half(),out_dtype=t.float32)
        f=a/sigma[0]**1.25
        save(key,f)
        save(key+'new',a/sigma[i]**1.25)
        C=t.bincount(1000*y+tops[:,i],minlength=1000000).view(1000,1000).float()
        tab,pop=table(C,2.)
        z=f/f.std(1,keepdim=True)-.5*pop.clamp_min(.03).log()
        save(key+'freq',z,'4q0freq')
        save(key+'post',condition(z,tab,10,.25),'4q0post')
    np.savez(tag+'.npz',**out)
    print('done',span(ts),'peak GB',round(t.cuda.max_memory_allocated()/1.e9,2))
if __name__=='__main__':run(sys.argv[1],sys.argv[2],float(sys.argv[3]),float(sys.argv[4]))
