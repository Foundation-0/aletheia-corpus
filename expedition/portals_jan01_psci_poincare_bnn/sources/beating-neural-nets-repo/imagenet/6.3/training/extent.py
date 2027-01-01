"""Matched descriptor budgets. More local regions versus more coordinates per region."""
from pilot import *
import posterior,stage
def profile(name):
    k,a,b,route,temp=map(int,name.split('_'))
    return dict(sizes=(288,204,144,102,72,51,36),k=k,dim=a,side=b,ctx='surround',
                cell=3,route=route,temperature=temp/100,weight=2.)
def learn(cfg,n=12288,count=144):
    lab.setup()
    t.cuda.manual_seed(0)
    h,c,p,r=stage.gather(n,cfg,count,stage.rawblocks)
    h[::2],c[::2],r[::2]=stage.rev(h[::2],c[::2],r[::2],cfg['ctx'])
    ext=m.marks(c.view(n,count,4,3),p.view(n,count,3)).flatten(0,1)
    d=lab.makepc(h,cfg['dim'])
    d.update({'s'+a:z for a,z in lab.makepc(r,cfg['side']).items()})
    d.update(offset=ext.mean(0),scale=ext.std(0).clamp_min(.2).reciprocal())
    z=stage.addside(stage.project(h,ext,d),r,d)
    ids=list(range(cfg['dim']))+list(range(cfg['dim'],cfg['dim']+cfg['route']))
    rest=sorted(set(range(z.size(1)))-set(ids))
    d['select']=t.tensor(ids,device=z.device)
    g=lab.fitmix(z[:,ids].contiguous(),cfg['k'],iters=15)
    a=b=0.
    for u in z.split(65536):
        w=stage.posterior(u[:,ids],g)
        f=u[:,rest]
        a=a+w.sum(0)[:,None]
        b=b+w.T@t.cat([f,f.square()],1)
    mean,sq=(b/a.clamp_min(1.)).chunk(2,1)
    for key,part in [('mu',mean),('inv',(sq-mean.square()).clamp_min(.14).rsqrt())]:
        out=z.new_empty(cfg['k'],z.size(1))
        out[:,ids]=g[key];out[:,rest]=part
        g[key]=out
    d.update(g)
    d['coef']=d['coef']/cfg['temperature']
    d['bias']=d['bias']/cfg['temperature']
    assert all(v.isfinite().all() for v in d.values())
    return d

def process(i,groups):
    b=40
    pix=np.memmap('pix',mode='c',dtype='u1',shape=(len(order),288,288,3))
    images=t.from_numpy(pix[:80000]).cuda()
    y=t.tensor(s.y[order[16000:80000]],device='cuda')
    for name in groups[i].split(','):
        if name=='skip':continue
        log('start',i,name)
        cfg=profile(name)
        d=learn(cfg)
        axes,_=m.prepare(cfg,y.device)
        log('dict',i,name)
        x=t.empty(len(images),cfg['k']*(1+2*d['mu'].size(1)),device='cuda',dtype=t.int8)
        good=t.tensor(True,device='cuda')
        for j in range(0,len(images),b):
            z=m.observe(images[j:j+b],cfg,d,axes,posterior.weights)
            good&=z.isfinite().all()
            x[j:j+b]=m.code(z)
            if j%40000==0:log('observe',i,name,j)
        assert good.item()
        res=assess(x,y,lam=2.)
        del x
        for key,p in zip(['base','low','high'],res):s.score(p,dev,name=name+key)
        np.savez_compressed('ext'+name+'.npz',row=dev,base=res[0],low=res[1],high=res[2])
        log('done',i,name)
if __name__=='__main__':
    groups=sys.argv[1:3]
    both(process,groups)
    ref=np.load('ext320_46_32_9_100.npz')['base']
    for name in ','.join(groups).split(','):
        if name not in ['skip','320_46_32_9_100']:
            pair('extent'+name,ref,np.load('ext'+name+'.npz')['base'],64000)
