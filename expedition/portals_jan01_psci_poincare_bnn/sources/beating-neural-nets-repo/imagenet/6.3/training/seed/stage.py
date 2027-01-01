import lab as l
from v3 import *
from lab import tick,span,s
import sys,os
from decisions import packed,debias
t.set_grad_enabled(False)

def learn(cfg,n=4096,count=144,fn=rawblocks):
    h,c,p,r=gather(n,cfg,count,fn)
    if cfg.get('mirror',1):
        h[::2],c[::2],r[::2]=rev(h[::2],c[::2],r[::2],cfg.get('ctx',''))
    e=attachment(c[None],p,cfg)[0]
    d=l.makepc(h,cfg['dim'])
    if r.size(-1):
        d.update({'s'+k:v for k,v in l.makepc(r,cfg['side']).items()})
    d.update(offset=e.mean(0),scale=1/e.std(0).clamp_min(.2))
    z=addside(project(h,e,d),r,d)
    nroute=cfg['route']
    gg=l.fitmix(z[:,:nroute],cfg['k'],iters=cfg.get('iters',15))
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
def gather(n,cfg,count,fn):
    vals=[[],[],[],[]]
    for j in range(16000,16000+n,64):
        rgb=t.from_numpy(l.pix[j:min(j+64,16000+n)]).cuda()
        h,c,p,r=fn(rgb,cfg)
        ids=t.randint(h.size(1),(len(rgb),count),device=rgb.device)
        idx=t.arange(len(rgb),device=rgb.device)[:,None]
        for a,v in zip(vals,[h[idx,ids],c[idx,ids],p[ids],r[idx,ids]]):
            a.append(v.flatten(0,1))
    return [t.cat(a) for a in vals]
def score(data,y,rows,out,name,lam=4,ex=1.5,bits=4,ref=None,probe=False):
    x,q=l.standard(data[len(rows):],data[:len(rows)])
    w,L=l.solve(x,y,lam)
    sigma,high=debias(x,y,w)
    sc=q.float()@w
    def report(sco,suf,base=None):
        a=l.pred(sco)
        label=name+suf
        s.score(a,rows,ref if base is None else base,label)
        out[label]=a
        return a
    before=report(sc,'raw')
    after=report(sc/sigma**ex,'cal',before)
    pp=report(q.float()@packed(w,bits)/sigma**ex,'',after if ref is None else ref)
    if probe:
        for e in (1.,1.25,1.75):
            report(q.float()@packed(w,bits)/sigma**e,'p'+str(e),pp)
    return pp
def options(name):
    cfg=dict(dim=46,route=46,color=1,position=1,k=128,sizes=(256,180,128,92,64),cell=4)
    mode=1
    for a in name.split('_'):
        if a=='base' or a=='save':continue
        elif a in ['surround','remote','match','ring','con','unsigned']:
            cfg.update(ctx=a,side=16 if a in ('match','con','ring') else 32)
        elif a=='center':mode=2
        elif a=='flat':mode=0
        elif a=='mild':mode=3
        elif a=='strong':mode=4
        elif a=='grey':cfg.update(color=0)
        elif a=='sat':cfg.update(saturation=True)
        elif a=='dense':cfg.update(sizes=(288,228,180,144,116,92,72,56,44,36))
        elif a=='large':cfg.update(sizes=(200,140,100,72,52,36))
        elif a=='small':cfg.update(cell=3,sizes=(288,204,144,102,72,51,36))
        elif a=='s3':cfg.update(cell=3,sizes=(255,180,126,90,63,45))
        elif a=='s5':cfg.update(cell=5,sizes=(285,205,145,100,70,50))
        elif a=='fix':cfg.update(route=46)
        elif a.startswith('k'):cfg.update(k=int(a[1:]))
        elif a.startswith('d'):cfg.update(dim=int(a[1:]),route=int(a[1:]))
        elif a.startswith('r'):cfg.update(route=int(a[1:]))
        elif a.startswith('s'):cfg.update(side=int(a[1:]))
        else: raise ValueError(a)
    return cfg,mode
def group(rank,names,n,tag):
    t.cuda.set_device(rank)
    l.setup()
    ts=tick()
    ims=t.from_numpy(l.pix[:16000+n]).cuda()
    y=t.tensor(s.y[l.rows[16000:16000+n]],device='cuda')
    rows=l.rows[:16000]
    out={'row':rows}
    print(rank,'load',span(ts))
    ref=None
    for name in names:
        cfg,mode=options(name)
        t.manual_seed(0)
        stamp=tick()
        d=learn(cfg)
        print(rank,name,'dict',span(stamp))
        data=l.extract(ims,cfg,d,mode,batch=32,func=measure)
        print(rank,name,'features',data.shape,'elapsed',span(stamp),'nonfinite',(~data.isfinite().all(1)).sum().item())
        pp=score(data,y,rows,out,name,ref=ref,probe='save' in name)
        if ref is None:ref=pp
        if 'save' in name:
            t.save((data.cpu(),cfg,mode,{k:v.cpu() for k,v in d.items()}),name+'.pt')
        print(rank,name,'time',span(stamp),'total',span(ts),'GB',t.cuda.max_memory_allocated()/1.e9)
        np.savez(tag+str(rank)+'.npz',**out)
def go(rank):
    group(rank,sys.argv[2+rank].split(','),int(sys.argv[4]),sys.argv[1])
if __name__=='__main__': t.multiprocessing.spawn(go,nprocs=2)
