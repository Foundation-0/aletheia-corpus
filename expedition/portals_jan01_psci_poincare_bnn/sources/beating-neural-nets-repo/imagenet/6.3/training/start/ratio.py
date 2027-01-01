"""Gaussian ratio of competitor measurements, compressed as one quadratic."""
import torch as t
from quadratic import fitpair

def estimate(x,y,width,nneg,floor,which="mean",upper=4.):
    neg=x.topk(nneg).indices
    ids,u,v,P,Q=fitpair(x.clamp(-2.,upper),y,neg,width,restore=0.,which=which)
    C=.5*(P+Q)
    s=(C.diagonal(dim1=1,dim2=2).clamp_min(.05)+floor).rsqrt()
    def precision(X):
        val,V=t.linalg.eigh(X*s[:,:,None]*s[:,None,:])
        val=val.clamp_min(1.)
        return (V/val[:,None,:])@V.mT,val.log().sum(1)
    A,l=precision(P)
    B,r=precision(Q)
    # Log f_pos - log f_hard, with a common diagonal floor.
    delta=.5*(u-v)*s
    E=(B-A)*.5
    slope=((A+B)@delta[:,:,None]).squeeze(-1)
    offset=.5*(r-l)+(delta[:,:,None]*(E@delta[:,:,None])).sum((1,2))
    val,vec=t.linalg.eigh(E)
    return ids,s,C*s[:,:,None]*s[:,None,:],E,val,vec,(u+v)*.5,slope,offset

def encode(result,rank):
    ids,s,C,E,val,V,center,slope,offset=result
    jj=val.abs().topk(rank).indices
    eig=val.gather(1,jj)
    U=V.gather(2,jj[:,None,:].expand(-1,V.size(1),-1))
    leftover=E-(U*eig[:,None])@U.mT
    offset=offset+(C*leftover).sum((1,2))
    # Fold scaling and translation into the affine and quadratic terms.
    W=U*s[:,:,None]
    b=slope*s
    peak=W.abs().amax(1).clamp_min(1.e-6)/127.
    code=(W/peak[:,None]).round().clamp_(-127,127).to(t.int8)
    step=eig*peak.square()
    projected=(code.float()*center[:,:,None]).sum(1)
    intercept=offset+(step*projected.square()).sum(1)-(b*center).sum(1)
    b=b-2*(code.float()*(step*projected)[:,None]).sum(2)
    return dict(other=ids.short(),linear=b.half(),offset=intercept,directions=code,coeff=step)

def score_ratio(q,par,upper,k=25):
    idx=q.topk(k).indices
    selected=par['other'][idx].long()
    z=q.clamp(-2.,upper).gather(1,selected.flatten(1)).view(len(q),k,-1)
    g=(z*par['linear'][idx].float()).sum(2)+par['offset'][idx]
    proj=(z[:,:,:,None]*par['directions'][idx].float()).sum(2)
    g=g+(proj.square()*par['coeff'][idx]).sum(2)
    return t.zeros_like(q).scatter_(1,idx,g.clamp_(-10.,10.))

def rank(score,par,cfg):
    z=score/score.std(1,keepdim=True).clamp_min(1.e-8)
    return z-par['freq']+cfg['strength']*score_ratio(z,par,cfg['upper'])
