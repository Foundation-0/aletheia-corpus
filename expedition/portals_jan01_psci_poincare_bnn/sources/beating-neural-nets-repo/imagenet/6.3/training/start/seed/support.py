"""Prototype weighting by class-conditional order statistics on fit."""
import numpy as np
import torch as t
import lab as l
from lab import tick,span
import fit,fieldfit as ff, influence
t.set_grad_enabled(False)
def evidence(i,cache,mu,w,sd):
    x,y,_,_=cache[i]
    center=mu.to(i); w=w.half().to(i); sd=sd.to(i)**1.25
    vals=[]
    for j in range(0,len(x),8192):
        z=fit.unitblocks(x[j:j+8192].cuda(),center)
        sc=t.mm(z,w,out_dtype=t.float32)/sd
        target=y[j:j+len(z),None]
        own=sc.gather(1,target).squeeze(1)
        sc.scatter_(1,target,-t.inf)
        vals.append(t.stack([own,sc.amax(1)],1))
    return t.cat(vals).to(0)
def order(v,y,n):
    ids=v.argsort(stable=True)
    ids=ids[y[ids].argsort(stable=True)]
    ranks=t.empty_like(v)
    ranks[ids]=(t.arange(len(y),device=y.device)+.5-(n.cumsum(0)-n)[y[ids]])/n[y[ids]]
    return ranks
def weights(kind,v,y,n):
    own,neg=v.unbind(1)
    var={'own':own,'other':-neg}.get(kind,own-neg)
    p=order(var,y,n)
    if kind=='quart':a=1.+.5*(p<.25)-.5*(p>=.75)
    elif kind=='hardend':a=1.+.75*(p<.25)
    elif kind=='softer':a=1.5-p
    elif kind=='light':a=1.5-order(own,y,n)
    elif kind=='gentle':a=1.625-1.25*order(own,y,n)
    elif kind=='intense':a=1.875-1.75*order(own,y,n)
    elif kind in ['slope','own','other']:a=1.75-1.5*p
    elif kind=='tri':a=2.-2.*p
    elif kind=='curve':a=.3+2.1*(1.-p)**2
    elif kind=='middle':a=1.8-1.6*p-.9*(p<.1)
    elif kind=='suppress':a=1.-.75*(p>=.75)
    else:raise ValueError(kind)
    return a*(n/t.bincount(y,weights=a,minlength=len(n)))[y]
def totals(i,cache,mu,coeffs):
    x,y,_,_=cache[i]
    center=mu.to(i)
    where=0 if i==0 else len(cache[0][1])
    co=coeffs[where:where+len(x)].to(i)
    a=t.zeros(len(center),co.size(1)*1000,device='cuda')
    for j in range(0,len(x),8192):
        z=fit.unitblocks(x[j:j+8192].cuda(),center)
        mark=(l.targets(y[j:j+len(z)])[:,None,:]*co[j:j+len(z),:,None]).flatten(1)
        # Accumulate in float even when there are many near-duplicate patches.
        for k in range(0,mark.size(1),2000):
            a[:,k:k+2000].add_(t.mm(z.T,mark[:,k:k+2000].half(),out_dtype=t.float32))
    return a
def centers(cache,mu,w,sd,y,cnt,kinds):
    evidence_fit=t.cat(fit.dual(evidence,cache,mu,w,sd))
    coeffs=t.stack([weights(name,evidence_fit,y,cnt) for name in kinds],1)
    a,b=fit.dual(totals,cache,mu,coeffs)
    a.add_(b.to(0))
    return list(a.split(1000,dim=1))
def adjust_center(w,S,n,beta,h):
    return h+beta*(w@((S.T@h)/n[:,None]))
def main(name,tag,lam=4.,beta=.65):
    ts=tick()
    cache=fit.dual(ff.read,name,False)
    n=cache[0][3];mu=(cache[0][2]+cache[1][2].to(0))/n
    y=t.cat([z[1].to(0) for z in cache])
    cnt=t.bincount(y).float()
    raw=np.memmap(name+'0.i8',mode='c',dtype='i1',shape=(16000,len(mu)))
    q=fit.unitblocks(t.from_numpy(raw).cuda(),mu)
    print('read',span(ts))
    G,S=fit.merge(fit.dual(ff.gram,cache,mu),False)
    W=fit.adjust(fit.solve(G,S,lam),S,cnt,beta)
    sigma=influence.sigmas(cache,mu,[W],len(y))[0]
    labels=['quart','suppress','hardend','softer','slope','tri','curve','middle','own','other']
    out={'row':fit.order[:16000]}
    for k in range(0,len(labels),5):
        names=labels[k:k+5]
        ss=centers(cache,mu,W,sigma,y,cnt,names)
        ws=[adjust_center(W,S,cnt,beta,influence.solve(G,m)) for m in ss]
        del ss
        if k==0:
            ws.insert(0,W);names.insert(0,'plain')
        influence.evaluate(cache,mu,G,ws,names,y,q,out)
        print('elapsed',span(ts),'peak GB',t.cuda.max_memory_allocated()/1.e9)
        np.savez_compressed(tag+'.npz',**out)
        del ws
if __name__=='__main__':
    import sys
    main(*sys.argv[1:3])
