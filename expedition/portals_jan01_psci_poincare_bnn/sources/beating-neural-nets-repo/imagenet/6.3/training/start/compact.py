"""Quantize a final direction and fit the post-compression conditional model."""
from active import *
import decision
from modes import fit_modes

def packed(U,w):
    bits,(mag,scale)=blocked.pack2(w,U,1.15,local=True)
    return dict(packed=bits,scale=(scale.float()*80).round_().clamp_(1,255).byte()),mag

def reduce_density(pr):
    ids,u,v,var,(av,ar),(bv,br)=pr
    return dict(other=ids.short(),mp=u.half(),mn=v.half(),norm=var.rsqrt().half(),
                vp=(ar*(1-1/av).sqrt()[:,None,:]).half(),
                vn=(br*(1-1/bv).sqrt()[:,None,:]).half(),
                det=(bv.log()-av.log()).sum(1))

def condition(fitraw,y,sd,exp,upper=4.,restore=0.,width=32,r=3,nneg=4):
    h=fitraw/sd**exp
    h.scatter_(1,y[:,None],0.)
    h.div_(h.std(1,keepdim=True))
    neg=h.topk(nneg).indices
    return reduce_density(fit_modes(h.clamp(-2,upper),y,neg,width,r,restore))

def fit_rule(cache,mu,y,cnt,U,S,w0,plan,beta):
    H=Scatter(cache,mu,y,cnt,U,S,w0,beta)
    w=w0
    for j,step in enumerate(plan):
        z=H.response(w)
        H.insert(z,knots=step['knots'],degree=step['degree'],addpos=step['addpos'],center=step['center'])
        del z
        w=H.solve(step['reg'],gamma=step['gamma'],keep=step.get('keep'))
        assert w.isfinite().all()
        log('equation',j+1,len(H.pos),len(H.neg))
    return w

def compress(cache,mu,y,U,w):
    par,mag=packed(U,w)
    W=decision.expand(par)
    a=allscore(cache,mu,[w,W.T])
    sd=radius(a[:,0],y)
    fitraw=a[:,1].contiguous().mul_(mag)
    assert (sd>0.).all()
    par['center']=mu
    return par,mag,sd,fitraw
def postfit(par,mag,sd,fitraw,y,exp,upper,restore,width,r,nneg,strength,eta=1.5,freq=.5):
    tab=cal(fitraw,y,sd,exp,5,freq,eta)
    a=dict(par,gain=mag/sd**exp,freq=tab['freq'])
    if eta:a.update(table=tab['table'])
    if strength:a.update(condition(fitraw,y,sd,exp,upper,restore,width,r,nneg))
    cfg=dict(strength=strength,eta=eta/144.,upper=upper)
    return a,cfg

def audit_bytes(cfg,d,par):
    _,extra=orig.prepare(cfg,t.device('cuda:0'))
    return int(32768+extra+sum(v.untyped_storage().nbytes() for obj in [d,par] for v in obj.values()))
def output(folder,src,cfg,d,par):
    import shutil
    path=Path(folder)
    path.mkdir()
    def cpu(obj):
        assert all(x.isfinite().all() for x in obj.values())
        return {k:x.cpu().contiguous().clone() for k,x in obj.items()}
    d=cpu(d);par=cpu(par)
    resident=audit_bytes(cfg,d,par)
    t.save((cfg,d,par),path/'data.pt')
    shutil.copyfile(src,path/'model.py')
    size=max(resident,os.path.getsize(path/'data.pt'))+os.path.getsize(path/'model.py')+65536
    log('model',folder,'resident',resident,'charged',size)
    assert size<=64*2**20
