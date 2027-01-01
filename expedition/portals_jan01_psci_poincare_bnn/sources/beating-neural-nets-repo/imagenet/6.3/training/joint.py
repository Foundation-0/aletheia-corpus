from hat import *

def class_means(x,y):
    a=x.new_zeros(1000,1000)
    for i in range(0,len(x),65536):
        sl=slice(i,i+65536)
        a+=mult(lab.targets(y[sl]).T.half(),x[sl].half())
    return a/t.bincount(y)[:,None]

def moments(x,y,idx,cl,select,mask=False):
    o=cl.argsort(stable=True)
    count=t.bincount(cl,minlength=1000)
    idx=idx[o]
    low=count.cumsum(0)-count
    av=[];cov=[]
    counts=count.tolist()
    for st in range(0,1000,50):
        h=slice(st,st+50)
        cols=select[h]
        m=count[h]
        a=t.arange(max(counts[h]),device=x.device)
        ix=idx[(low[h,None]+a[None]).clamp_max(len(idx)-1)]
        z=x[ix[:,:,None],cols[:,None,:]]
        ok=(a[None,:]<m[:,None])[:,:,None]
        if mask:ok=ok&(y[ix][:,:,None]!=cols[:,None,:])
        w=ok.expand_as(z).float()
        v=(z*w).sum(1)/w.sum(1).clamp_min(1.)
        u=(z-v[:,None])*w
        g=(u.mT@u)/(w.mT@w).clamp_min(1.)
        av.append(v)
        cov.append(g)
    return t.cat(av),t.cat(cov)

def stats(x,y,width,nneg=4,upper=9.,own=True,mask=False,select='mean'):
    z=x.clamp(-2,upper)
    ids=t.arange(len(y),device=y.device)
    neg=x.scatter(1,y[:,None],-t.inf).topk(nneg).indices
    freq=t.bincount(neg[:,0],minlength=1000).float()
    means=class_means(z,y)
    if select=='mix':
        means=means+.5*class_means(z,neg[:,0])
    means.diagonal().fill_(t.inf if own else -t.inf)
    sel=means.topk(width).indices
    u,P=moments(z,y,ids,y,sel)
    v,Q=moments(z,y,ids[:,None].expand_as(neg).flatten(),neg.flatten(),sel,mask)
    return (sel,u,v,P,Q),(freq/freq.mean()).clamp_min(.03).log()

def likelihood(raw,floor=.5,prior='clip'):
    ids,u,v,P,Q=raw
    C=.5*(P+Q)
    s=(C.diagonal(dim1=1,dim2=2).clamp_min(.05)+floor).rsqrt()
    def precision(X):
        val,V=t.linalg.eigh(X*s[:,:,None]*s[:,None,:])
        if prior=='clip':val=val.clamp_min(1.)
        elif prior=='smooth':val=val.clamp_min(0)+floor
        elif prior=='ridge':val=val.clamp_min(0)+floor*s.square().mean(1,True)
        return (V/val[:,None,:])@V.mT,val.log().sum(1)
    A,l=precision(P)
    B,r=precision(Q)
    delta=.5*(u-v)*s
    E=(B-A)*.5
    slope=((A+B)@delta[:,:,None]).squeeze(-1)
    offset=.5*(r-l)+(delta[:,:,None]*(E@delta[:,:,None])).sum((1,2))
    val,vec=t.linalg.eigh(E)
    return ids,s,C*s[:,:,None]*s[:,None,:],E,val,vec,(u+v)*.5,slope,offset

def norm(d):
    return d/d.std(1,keepdim=True).clamp_min(1e-7)
def data():
    z=t.load('z.pt',weights_only=True,map_location='cuda',mmap=True)
    hat=t.load('hat.pt',weights_only=True,map_location='cuda')
    return z,hat

def run():
    z,hat=data()
    y=z['y']
    ref=np.load('pair_two.npz')['after']
    allpred={}
    for tag,upper,own,mask,nneg in [
        ('masked',4.,False,True,4),('fill',4.,False,False,4),('full',9.,False,False,4),
        ('own',9.,True,False,4),('one',9.,True,False,1),('many',9.,True,False,12)]:
        exp=1.35
        v=norm(z['devx']/z['sd']**exp)
        if mask:u=z['x']+z['b']
        else:u=loo(z['x'],z['fp'],y,z['b'],**hat)
        u=u/z['sd']**exp
        if mask:u.scatter_(1,y[:,None],0.)
        u=norm(u)
        raw,f=stats(u,y,192,nneg,upper,own,mask)
        log('moments',tag,'means/sd',*(round(float(a),3) for a in [raw[1][:,0].mean(),raw[2][:,0].mean(),raw[3][:,0,0].mean().sqrt(),raw[4][:,0,0].mean().sqrt()]))
        best=None
        for method,prior,rk in [('clip',.5,10),('clip',.25,10),('smooth',.5,10),('clip',.5,192)]:
            a=ratio.encode(likelihood(raw,prior,method),rk)
            effect=t.cat([m.score_ratio(s,a,upper) for s in v.split(400)])
            for g in [.15,.30,.5,.85,2.]:
                score=v-f*.5+g*effect
                hit=ranks(score)
                key=f'{tag}{method}{prior}r{rk}g{g}'
                allpred[key]=hit
                pick=(int((hit[:,0]==s.y[dev]).sum()),int((hit==s.y[dev,None]).any(1).sum()))
                if rk==10 and (best is None or pick>best[0]):best=pick,key,hit
                if prior==.5 and g==.30 or rk==10 and method=='clip' and prior==.5:s.score(hit,dev,ref,key)
        pair('joint'+tag,ref,best[-1],detail=True)
        log('best',best[:2])
        np.savez_compressed('joint.npz',row=dev,**allpred)
    log('done')
if __name__=='__main__':run()
