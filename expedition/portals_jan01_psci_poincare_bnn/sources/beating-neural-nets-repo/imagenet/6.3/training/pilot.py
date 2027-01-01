"""Kernel form of a pilot pooled discriminant on exactly 64 fit items per class."""
from core import *

def assess(obs,y,lam=1.,power=.75,beta=.65):
    n=len(y)
    cnt=t.bincount(y,minlength=1000).float()
    assert (cnt==64).all()
    labels=lab.targets(y)
    mu=sum(q.float().sum(0) for q in obs[16000:].split(4096))/n
    q=fit.unitblocks(obs,mu)
    x=q[16000:]
    if power:
        between=mult(labels.T.half(),x).square().sum(0)
        within=sum(a.float().square().sum(0) for a in x.split(4096)).clamp_min(1.e-8)
        ratio=between/within
        gain=(ratio/ratio.median()).clamp(.3,5.).pow(power*.5)
        q.mul_(gain.half())
    K=t.zeros(n,n,device=x.device)
    Dv=t.zeros(16000,n,device=x.device)
    for i in range(0,x.shape[1],16384):
        sl=slice(i,i+16384)
        K.add_(mult(x[:,sl],x[:,sl].T))
        Dv.add_(mult(q[:16000,sl],x[:,sl].T))
    del x,q
    out=[]
    for r in [lam,.25*lam,4*lam]:
        G=K.clone()
        G.diagonal().add_(r)
        L=t.linalg.cholesky(G,out=G)
        A=t.cholesky_solve(labels,L)
        Z=K@A
        inverse=t.linalg.inv(t.eye(1000,device=y.device)-beta*(labels.T@Z)/cnt[:,None])
        raw=Dv@(A@inverse)
        fitz=Z@inverse
        sd=radius(fitz,y)
        assert sd.min()>0
        out.append(ranks(predict(fitz,sd,y,raw,1.35)))
        del L,G
    return out

def transform(u,mode):
    b=len(u)
    y=u.view(b,-1,193).float()/16.
    if mode.startswith('part'):
        a,c={'mass':(0,1),'first':(1,97),'second':(97,193),'inner':(1,47),'mark':(47,65),'outer':(65,97)}[mode[4:]]
        if mode[4:] in ['mark','inner','outer']:
            y=t.cat([y[:,:,a:c],y[:,:,a+96:c+96]],2)
        else:y=y[:,:,a:c]
    elif mode.startswith('power'):
        v=float(mode[5:])
        rms=y.norm(dim=2,keepdim=True).clamp_min(1.e-5)
        y=y.sign()*y.abs().pow(v)
        y=y*rms/y.norm(dim=2,keepdim=True).clamp_min(1.e-6)
    elif mode.startswith('burst'):
        y=y*y.norm(dim=2,keepdim=True).clamp_min(1.).pow(float(mode[5:]))
    elif mode.startswith('offset'):
        y=y+float(mode[6:])*y.abs()
    elif mode.startswith('soft'):
        y=y/(1.+y.square()*float(mode[4:])).sqrt()
    elif mode.startswith('var'):
        y=y.abs()
    else:assert mode=='control'
    return (m.unit(y.flatten(1))*4096).half()
def worker(i,options):
    raw=arrays(False,'localimage')[0][:80000]
    data=t.empty_like(raw,device='cuda')
    # Parallel chunked file reads
    for k,x in enumerate(raw.split(8192)):data[8192*k:8192*k+len(x)].copy_(x)
    y=t.tensor(s.y[order[16000:80000]],device='cuda')
    log('pilot',i)
    for mode in options[i].split(','):
        if mode=='skip':continue
        u=None
        for k,r in enumerate(data.split(1024)):
            f=transform(r,mode)
            if u is None:u=t.empty(len(data),f.size(1),device='cuda',dtype=f.dtype)
            u[k*1024:k*1024+len(r)]=f
        log('obs',i,mode,u.shape)
        vals=assess(u,y)
        del u
        np.savez_compressed('pil'+mode+'.npz',row=dev,**dict(zip(['base','low','high'],vals)))
        for name,val in zip(['base','low','high'],vals):s.score(val,dev,name=mode+name)
        log('end',i,mode,t.cuda.max_memory_allocated()/1.e9)
def main():
    both(worker,sys.argv[1:3])
    ref=np.load('pilcontrol.npz')['base']
    for mode in ','.join(sys.argv[1:3]).split(','):
        if mode not in ('control','skip'):
            pair('pil'+mode,ref,np.load('pil'+mode+'.npz')['base'],64000)
if __name__=='__main__':main()
