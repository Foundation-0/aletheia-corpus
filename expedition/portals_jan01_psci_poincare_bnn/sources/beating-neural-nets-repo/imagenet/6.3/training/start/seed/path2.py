"""Second probe. Factor routing from conditional measurements."""
import lab as l
from vision import *
from lab import tick,span,s
import sys,time
t.set_grad_enabled(False)

def reflect(h,col):
    # orientation phi -> pi-phi
    g=h.view(*h.shape[:-1],4,4,8)
    f=g.flip([-2,-1]).roll(5,-1)
    return f.reshape_as(h),col.reshape(*col.shape[:-2],2,2,3).flip(-2).reshape_as(col)
def extra(c,p,cfg):
    e=more(c,p,cfg)
    return e
def train(cfg,n=4096,count=144):
    h,col,p=l.gather(n,cfg,count)
    if cfg.get('mirror'):
        h[::2],col[::2]=reflect(h[::2],col[::2])
    e=extra(col[None],p,cfg)[0]
    d=l.makepc(h,cfg['dim'])
    d.update(offset=e.mean(0),scale=1/e.std(0).clamp_min(.2))
    z=project(h,e,d)
    nroute=cfg.get('route',z.size(1))
    gg=l.fitmix(z[:,:nroute],cfg['k'])
    d.update(gg)
    if nroute<z.size(1):
        a=0;b=0
        for u in z.split(65536):
            w=posterior(u[:,:nroute],d)
            v=u[:,nroute:]
            a=a+w.sum(0)[:,None]
            b=b+w.T@t.cat([v,v.square()],1)
        m,v=(b/a.clamp_min(1)).chunk(2,1)
        d['mu']=t.cat([d['mu'],m],1)
        d['inv']=t.cat([d['inv'],(v-m.square()).clamp_min(.14).rsqrt()],1)
    return d
def observe(rgb,cfg,d,mode):
    h,col,pos=local(rgb,cfg)
    w0=weights(col,pos,mode) if mode==1 else None
    if mode==2:
        p=t.stack([pos[:,0]*.5+.125,pos[:,1].abs()],1).amax(1)
        w0=(1.6-2*p)[None,:,None]
    m=0.
    for j in range(2 if cfg.get('mirror') else 1):
        if j: h,col=reflect(h,col)
        z=project(h,extra(col,pos,cfg),d)
        w=posterior(z[:,:,:cfg.get('route',None)],d)
        if w0 is not None: w.mul_(w0)
        m=m+moments(z,w,d)
    return m

def config(name):
    cfg=dict(dim=46,color=1,position=1,k=128,sizes=(256,180,128,92,64),cell=4)
    if 'grey' in name: cfg.update(color=0,dim=61)
    if 'fold' in name: cfg.update(mirror=1)
    if 'side' in name: cfg.update(route=cfg['dim'])
    if 'soft' in name: cfg.update(route=cfg['dim']+3)
    if 'wide' in name: cfg.update(k=256)
    mode=2 if 'center' in name else 0 if 'flat' in name else 1
    return cfg,mode

def group(rank,names,train_n=64000):
    t.cuda.set_device(rank)
    l.setup()
    t0=tick()
    z=t.from_numpy(l.pix[:16000+train_n]).cuda()
    print(rank,'load',span(t0))
    y=t.tensor(s.y[l.rows[16000:16000+train_n]],device='cuda')
    testrows=l.rows[:16000]
    out={'row':testrows}
    for name in names:
        cfg,mode=config(name)
        t.manual_seed(0)
        ts=tick()
        d=train(cfg)
        print(rank,name,'dict',span(ts))
        data=l.extract(z,cfg,d,mode,func=observe)
        print(rank,name,'features',data.shape,'elapsed',span(ts),'nonfinite',(~data.isfinite().all(1)).sum().item())
        x,q=l.standard(data[16000:],data[:16000])
        for lam in (1.,3.,12.,48.):
            w,L=l.solve(x,y,lam)
            sc=q.float()@w
            pp=l.pred(sc)
            s.score(pp,testrows,out.get('ref'),name+'-'+str(lam))
            out[name+str(int(lam))]=pp
            if lam==3. and 'ref' not in out: out['ref']=pp
        if 'save' in name:
            t.save((data.cpu(),cfg,mode,{k:v.cpu() for k,v in d.items()}),name+'.pt')
        print(rank,name,'done',span(ts),'total',span(t0),'GB',t.cuda.max_memory_allocated()/1.e9)
        np.savez(sys.argv[1]+str(rank)+'.npz',**out)
def go(rank):
    group(rank,sys.argv[2+rank].split(','),int(sys.argv[4]))
if __name__=='__main__':
    t.multiprocessing.spawn(go,nprocs=2)
