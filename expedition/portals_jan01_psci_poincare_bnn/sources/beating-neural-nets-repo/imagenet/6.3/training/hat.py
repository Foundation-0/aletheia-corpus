from core import *
def hatdiag(U,ca,mu,cols=6144):
    # Estimate diag(X (U' U)^(-1) X') by a single random trace sketch.
    R=t.randn(len(mu),cols,device='cuda')
    for j in reversed(range(len(U))):
        a=U[j]
        h=j*blocked.B
        n=len(a)
        v=a.to(0)
        if h+n<len(R):R[h:h+n].addmm_(v[:,n:],R[h+n:],alpha=-1.)
        R[h:h+n].copy_(t.linalg.solve_triangular(v[:,:n],R[h:h+n],upper=True))
        del v
    def norms(i):
        r=R.to(i,dtype=t.half)
        return t.cat([mult(x,r).square().mean(1) for j,x in each(i,ca,mu)])
    h=t.cat([u.to(0) for u in both(norms)])
    log('hat',float(h.mean()),float(h.std()),float(h.min()),float(h.max()))
    return h
def recover(w,phi,S,fp,y):
    n=t.bincount(y).float()
    c=.65*(S.T@w/n[:,None])
    own=fp.gather(1,y[:,None])
    p=t.stack(phi,1)
    coef=45.*reduce_by(p*own,y)
    log('pos coeff',coef.mean(0),coef.std(0))
    return c,1-(p*coef[y]).sum(1)
def loo(x,fp,y,b,h,c,pc,mode=1.):
    i=t.arange(len(y),device=y.device)
    z=fp-c[y]
    z[i,y]-=pc
    return x+b+z*(mode*h/(1.-h))[:,None]
def main():
    w,mu,coef,phi,idx,w0=t.load('w.pt',weights_only=True,map_location='cuda')
    U,S=load_tri(D,'u')
    meta=arrays(False,'localimage')
    ca=[[meta[0][16000:]],[meta[1]]]
    h=hatdiag(U,ca,mu)
    del U,ca,meta
    z=t.load('z.pt',weights_only=True,map_location='cuda',mmap=True)
    sd,y=z['sd'],z['y']
    c,pc=recover(w,phi,S,z['fp'],y)
    print('pc',pc.mean(),pc.std())
    t.save(dict(h=h,c=c,pc=pc),'hat.pt')
    for a in [.75,1.,1.25]:
        u=loo(z['x'],z['fp'],y,z['b'],h,c,pc,a)/sd**1.35
        norm=u.std(1)
        u/=norm[:,None]
        own=u.gather(1,y[:,None])[:,0]
        print(a,'fit-estimated mean',float(norm.mean()),'own',float(own.mean()),float(own.std()),'peak',u.amax(1).quantile(u.new_tensor([.1,.5,.9])).tolist(),'hit',float((u.argmax(1)==y).float().mean()))
    log('done')
if __name__=='__main__':main()
