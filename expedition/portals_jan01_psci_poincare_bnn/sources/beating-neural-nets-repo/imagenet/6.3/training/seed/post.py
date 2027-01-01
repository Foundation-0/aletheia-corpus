"""Estimate the distribution of distractors on fit, then test conditional decisions."""
import sys,time,os
import torch as t
import numpy as np
import lab,sample as s,model,fit
from lab import tick,span
t.set_grad_enabled(False)

def fit_sample(i,name,folder):
    x,y,_,n=fit.read(i,name,False)
    cfg,d,info=t.load(folder+'/data.pt',map_location='cuda:'+str(i),weights_only=True)
    w=model.expand(info['packed'])
    tops=[];sq=0;ss=0;ct=0
    for j in range(0,len(x),4096):
        q=fit.unitblocks(x[j:j+4096],info['center'])
        sc=t.mm(q,w.T,out_dtype=t.float32)*info['gain']
        sc.scatter_(1,y[j:j+len(q),None],0.)
        sq=sq+sc.square().sum(0)
        ss=ss+sc.sum(0)
        ct=ct+sc.pow(3).sum(0)
        sc.scatter_(1,y[j:j+len(q),None],-t.inf)
        sc/=sc.masked_fill(sc==-t.inf,0.).std(1,keepdim=True)
        v,b=sc.topk(32)
        tops.append((v,b))
    return (y.cpu(),t.cat([p[0] for p in tops]).cpu(),t.cat([p[1] for p in tops]).cpu(),
            ss.cpu(),sq.cpu(),ct.cpu())

def matrix(y,b,k):
    j=b[:,:k]
    return t.bincount((y[:,None]*1000+j).flatten(),minlength=1000000).view(1000,1000).float()
def table(count,prior):
    pop=count.sum(0)
    factor=pop/pop.mean()
    base=(count.sum(1,keepdim=True)/1000)*factor[None,:]
    m=((count+prior)/(base+prior)).log()
    m.diagonal().zero_()
    return m,factor

def condition(score,m,l,eta):
    v,g=score.topk(l)
    corr=m[g[:,:,None],g[:,None,:]].sum(2)/(l-1)
    return score.scatter(1,g,v+eta*corr)

def test(name,folder,tag):
    ts=tick()
    vals=fit.dual(fit_sample,name,folder)
    print('fit sample',span(ts))
    y,v,b=[t.cat([a[k] for a in vals]).cuda() for k in range(3)]
    ss,sq,ct=[(vals[0][k]+vals[1][k]).cuda() for k in range(3,6)]
    cfg,d,info=t.load(folder+'/data.pt',map_location='cuda:0',weights_only=True)
    qraw=t.from_numpy(np.memmap(name+'0.i8',mode='c',dtype='i1',shape=(16000,len(info['center'])))).cuda()
    a=model.score(fit.unitblocks(qraw,info['center']),info)
    row=fit.order[:16000]
    z=a/a.std(1,keepdim=True)
    out={'row':row}
    def report(key,r):
        p=lab.pred(r)
        s.score(p,row,out.get('orig'),key)
        out[key]=p
    report('orig',z)
    sd=(sq/len(y)).sqrt()
    sk=ct/len(y)/sd**3
    for u in [-.5,-.25,.25,.5]:
        report('sd'+str(u),z/sd**u)
        report('sk'+str(u),z-u*sk)
    for k in [1,5,20]:
        c=matrix(y,b,k)
        ma,pop=table(c,2.)
        freq=pop.clamp_min(.03).log()
        print('k',k,'range',freq.min().item(),freq.max().item())
        for val in [.125,.25,.5,1.,1.5]:
            report(f'freq{k}-{val}',z-val*freq)
        for l in [3,10]:
            for val in [.25,.5,1.]:
                report(f'cond{k}-{l}-{val}',condition(z,ma,l,val))
                report(f'both{k}-{l}-{val}',condition(z-.5*freq,ma,l,val))
    np.savez(tag+'.npz',**out)
    print('done',span(ts))
if __name__=='__main__':test(*sys.argv[1:])
