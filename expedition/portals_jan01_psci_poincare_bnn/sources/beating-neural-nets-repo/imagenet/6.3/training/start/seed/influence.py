"""Ablations of the empirical class centers and the shared covariance penalty."""
import sys,time
import torch as t
import numpy as np
import lab as l, sample as s, fieldfit as ff, fit, blocked
from lab import tick,span
import deployed as M
t.set_grad_enabled(False)

def sigmas(cache,mu,ws,n):
    v=fit.dual(ff.moment,cache,mu,ws,False)
    a,b=[v[0][k]+v[1][k].to(0) for k in range(2)]
    return ((b-a.square()/n)/(n-1)).sqrt().float()
def reliab(i,cache,mu,w,sd):
    x,y,_,_=cache[i]
    center=mu.to(i)
    w=w.half().to(i)
    a=sd.to(i)**1.25
    result=[]
    for j in range(0,len(x),8192):
        z=fit.unitblocks(x[j:j+8192].cuda(),center)
        sc=t.mm(z,w,out_dtype=t.float32)/a
        truth=y[j:j+len(z),None]
        own=sc.gather(1,truth).squeeze(1)
        sc.scatter_(1,truth,-t.inf)
        result.append(own-sc.amax(1))
    return t.cat(result).cpu()

def grouped(i,cache,mu,ranks):
    x,y,_,_=cache[i]
    center=mu.to(i)
    v=ranks[(len(cache[0][1]) if i else 0):][:len(x)].to(i)
    a=t.zeros(len(center),2000,device='cuda')
    for j in range(0,len(x),8192):
        z=fit.unitblocks(x[j:j+8192].cuda(),center)
        t0=l.targets(y[j:j+len(z)])
        w=v[j:j+len(z),None]
        marks=t.cat([t0*(w<.25),t0*(w>=.75)],1)
        a.add_(t.mm(z.T,marks.half(),out_dtype=t.float32))
    return a

def solve(L,S):
    return t.linalg.solve_triangular(L.T,t.linalg.solve_triangular(L,S,upper=False),upper=True)
def reweighted(cache,mu,W,L,S,y,cnt,beta,sd):
    margin=t.cat(fit.dual(reliab,cache,mu,W,sd)).cuda()
    ii=margin.argsort(stable=True)
    order=ii[y[ii].argsort(stable=True)]
    ranks=t.empty_like(margin)
    base=cnt.cumsum(0)-cnt
    ranks[order]=(t.arange(len(y),device=y.device)+.5-base[y[order]])/cnt[y[order]]
    print('margin quartiles',margin.quantile(margin.new_tensor([.25,.5,.75])).tolist())
    u,v=fit.dual(grouped,cache,mu,ranks)
    a,b=(u+v.to(0)).chunk(2,1)
    # Preserve total positive mass in every category.
    counts_a=t.bincount(y[ranks<.25],minlength=1000).float()
    counts_b=t.bincount(y[ranks>=.75],minlength=1000).float()
    def est(F):
        g=solve(L,F)
        return g+beta*(W@((S.T@g)/cnt[:,None]))
    ans=[W]
    for p,q in [(-.5,.5),(.5,-.5),(-.6,-.6),(-.75,0.),(0.,-.75)]:
        X=S+p*a+q*b
        adj=cnt/(cnt+p*counts_a+q*counts_b)
        ans.append(est(X*adj[None,:]))
    return ans

def evaluate(cache,mu,L,ws,names,y,q,out,post=True):
    sd=sigmas(cache,mu,ws,len(y))
    if post:
        levels=[1.25,1.5]
    else:levels=[1.25]
    for i,(w,name) in enumerate(zip(ws,names)):
        packed,mag=ff.pack(w,L,'3',1024)
        z=M.expand(dict(packed=packed))
        f=t.mm(q,z.T,out_dtype=t.float32)
        gains=[mag/sd[i]**a for a in levels]
        if post:
            neg=t.cat([a.to(0) for a in fit.dual(ff.pick,cache,mu,z,gains)])
        for j,e in enumerate(levels):
            score=f*gains[j]
            key=name+str(e)
            out[key]=l.pred(score).astype(np.int16)
            s.score(out[key],out['row'],out.get('plain'+str(e)),key)
            if post:
                fr,tab=ff.extra(y,neg[:,j])
                params=dict(freq=.5*fr,table=tab,eta=mu.new_tensor(.25/144))
                out[key+'post']=l.pred(M.adjust(score,params)).astype(np.int16)
                s.score(out[key+'post'],out['row'],out.get('plain'+str(e)+'post'),key+'post')

def run(name,tag,r,beta):
    ts=tick()
    cache=fit.dual(ff.read,name,False)
    n=cache[0][3]
    mu=(cache[0][2]+cache[1][2].to(0))/n
    y=t.cat([z[1].to(0) for z in cache])
    cnt=t.bincount(y).float()
    raw=np.memmap(name+'0.i8',mode='c',dtype='i1',shape=(16000,len(mu)))
    q=fit.unitblocks(t.from_numpy(raw).cuda(),mu)
    print('read',span(ts))
    Gs=fit.dual(ff.gram,cache,mu)
    G,S=fit.merge(Gs,True)
    print('merge',span(ts))
    out={'row':fit.order[:16000]}
    for k,(exp,axis) in enumerate([(0,'all'),(1,'all'),(-1,'all'),(1,'word'),(1,'dimension')]):
        if k:G.copy_(Gs[1][0])
        factor=blocked.penalty([G],S,cnt,exp,axis)
        G.diagonal().add_(r*factor)
        w=fit.solve(G,S,0)
        W=fit.adjust(w,S,cnt,beta)
        labels=[axis+str(exp)]
        if k==0:
            sd=sigmas(cache,mu,[W],len(y))[0]
            ws=reweighted(cache,mu,W,G,S,y,cnt,beta,sd)
            labels=['plain','easy','hard','mid','dropHard','dropEasy']
        else:
            ws=[W]
        evaluate(cache,mu,G,ws,labels,y,q,out)
        del ws
        print('elapsed',span(ts),'peak',t.cuda.max_memory_allocated()/1.e9)
        np.savez_compressed(tag+'.npz',**out)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],float(sys.argv[3]),float(sys.argv[4]))
