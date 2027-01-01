"""Test whether class relatedness, individual examples, or their covariance matters."""
from systems import *

def rivals(z,y,k=2):
    sd=radius(z,y)
    a=(z/sd**1.25).scatter_(1,y[:,None],0.)
    a=a/a.std(1,keepdim=True)
    a.scatter_(1,y[:,None],-t.inf)
    return a.topk(k)
def collect(i,cache,mu,idx,coeff):
    off=len(cache[0][1]) if i else 0
    labels=cache[i][1]
    out=t.zeros(len(mu),1000*(1+coeff.size(1)),device='cuda')
    for j,x in each(i,cache,mu):
        l=slice(off+j,off+j+len(x))
        p=lab.targets(labels[j:j+len(x)])
        pos=(p[:,None,:]*coeff[l,:,None].to(i)).flatten(1)
        neg=t.zeros_like(p).scatter_(1,idx[l].to(i),1.)
        g=t.cat((neg,pos),1)
        for k in range(0,g.size(1),2000):
            out[:,k:k+2000].add_(mult(x.T,g[:,k:k+2000].half()))
    return out
def unitshift(w,v):
    return (w.norm(dim=0)/v.norm(dim=0).clamp_min(1.e-9))*v
def negshift(cache,mu,y,cnt,U,S,w0,z,k=2,beta=.65):
    _,idx=rivals(z,y,k)
    g=total(collect,cache,mu,idx,y.new_empty(len(y),0,dtype=t.float32))
    v=correction(U,g,w0,S,cnt,beta)
    return v

def terms(U,S,w0,cnt,h,cts,beta=.65):
    Q=[];V=[]
    for a,c in zip(h.split(1000,dim=1),cts):
        r=(a-S*(c/cnt)[None])/c.sqrt()[None]
        Q.append(r)
        V.append(correction(U,r,w0,S,cnt,beta))
    return Q,V
def constrained(w0,Q,V,reg):
    gram=t.stack([t.stack([(r*v).sum(0) for v in V],1) for r in Q],1)
    gram=.5*(gram+gram.mT)
    rhs=t.stack([(r*w0).sum(0) for r in Q],1).unsqueeze(-1)
    penalty=t.diag(w0.new_tensor(reg).reciprocal())
    weights=t.linalg.solve(gram+penalty,rhs).squeeze(-1)
    w=w0.clone()
    for g,v in enumerate(V):w.addcmul_(v,weights[:,g][None,:],value=-1.)
    return w,weights
def judge(q,cache,mu,y,candidates,ref,batch=4):
    pp={}
    for j in range(0,len(candidates),batch):
        group=list(candidates.items())[j:j+batch]
        z=allscore(cache,mu,[w for key,w in group])
        for i,(name,w) in enumerate(group):
            v=z[:,i].contiguous()
            a=predict(v,radius(v,y),y,mult(q,w.half()))
            pp[name]=pair(name,ref,a)
        del z,v
    return pp

def tests():
    cache,mu,y,cnt,q=trainset()
    U,S,w0=system(cache,mu,cnt,load="axis")
    w=t.from_numpy(np.fromfile('axisW.bin',dtype='f4').reshape(D,1000)).cuda()
    z=allscore(cache,mu,[w0,w])
    # Candidate opposite-class evidence from the plain pooled estimate.
    a,idx=rivals(z[:,0],y)
    coeff,cts=strata(z[:,0],y,cnt)
    # Add a hard-vs-easy competitor split with its own positive mass.
    p=support.order(a[:,0],y,cnt)
    bands=(p*3).long().clamp_max(2)
    side=(bands[:,None]==t.arange(3,device=p.device)).float()
    ns=t.bincount(bands*1000+y,minlength=3000).float().view(3,1000)
    h=total(collect,cache,mu,idx,t.cat((coeff,side),1))
    log("moments")
    v=correction(U,h[:,:1000],w0,S,cnt)
    conf=post.matrix(y,idx,2)
    cluster=w0@(conf/cnt[:,None])
    d=unitshift(w,v)
    log('cos neg/clusters',float(((v*cluster).sum(0)/v.norm(dim=0)/cluster.norm(dim=0)).mean()))
    pos=w-.1*d
    mainfp=ranks(predict(z[:,1],radius(z[:,1],y),y,mult(q,w.half())))
    zs=allscore(cache,mu,[pos])
    main=pair('twocontrol',mainfp,predict(zs[:,0],radius(zs[:,0],y),y,mult(q,pos.half())),detail=True)
    del zs
    comp=unitshift(w,cluster)
    within=unitshift(w,v-cluster)
    cand={}
    for name,move in [('classes',comp),('samples',within)]:
        for a0 in [.05,.10,.15]:cand[name+str(a0)]=w-a0*move
    cand['nonorm']=w-v*(.1*w.norm()/v.norm())
    cand['nocovneg']=w0-.1*unitshift(w0,v)
    # Estimate competitive direction again with the new positive covariance in place.
    vn=negshift(cache,mu,y,cnt,U,S,w0,z[:,1])
    cand['late']=w-.1*unitshift(w,vn)
    del comp,within,z
    judge(q,cache,mu,y,cand,main)
    del cand
    Q,V=terms(U,S,w0,cnt,h[:,1000:],t.cat((cts,ns)))
    log("terms obtained")
    cntneg=conf.sum(0).clamp_min(1).sqrt()
    hard=h[:,:1000]/cntneg
    candidates={}
    for n in (6,9):
        x,_=constrained(w0,Q[:n],V[:n],[150.]*n)
        candidates["pos"+str(n)]=x
        if n>6:candidates["hand"+str(n)]=x-.1*unitshift(x,v)
        # Explicit conditional variance for the hardest negative stratum.
        for scale in [1.,5.,40.]:
            x,weights=constrained(w0,Q[:n]+[hard],V[:n]+[v/cntneg],[150.]*n+[scale])
            log('joint norm',n,scale,round(float(((x-w).norm(dim=0)/w.norm(dim=0)).mean()),4))
            candidates['joint'+str(n)+'x'+str(int(scale))]=x
    del Q,V
    judge(q,cache,mu,y,candidates,main)
    log("done GB",t.cuda.max_memory_allocated()/1.e9)
if __name__=='__main__':tests()
