"""Full-width covariance experiment. No dev examples enter the fitted moments."""
from regime import *
import ratio,combined

def train_parts(recipe,final=False):
    ca,mu,y,cnt,q=dataset(final,'localimage')
    a,mag,sd,x,b=solve_model(ca,mu,y,cnt,**recipe,correct=True)
    return a,mag,sd,x,b,y,cnt,q

def policy(a,mag,sd,x,b,y,width=128,nneg=4,floor=.5,which="mean",upper=4.,exp=1.75,correct=0.):
    z=x+correct*b if correct else x
    gain=mag/sd**exp
    u=z/sd**exp
    u.scatter_(1,y[:,None],0.)
    u.div_(u.std(1,keepdim=True).clamp_min_(1e-8))
    top=u.argmax(1)
    pop=t.bincount(top,minlength=1000).float()
    freq=(pop/pop.mean()).clamp_min(.03).log()
    result=ratio.estimate(u,y,width,nneg,floor,which,upper)
    return dict(a,gain=gain),freq,result

def final_parameters(parts,settings):
    prior,freq,result=policy(*parts[:6],**settings['likelihood'])
    prior.update(ratio.encode(result,settings['rank']),freq=freq*settings['freq'])
    cfg=dict(upper=settings['likelihood'].get('upper',4.),strength=settings['strength'])
    return prior,cfg

def trial(tag,recipe):
    cfg,d=t.load('localimage.pt',map_location='cpu',weights_only=True)
    a,mag,sd,x,b,y,cnt,q=train_parts(recipe)
    z=mult(q,decision.expand(a).T)
    ref=np.load('C-expected.npz')['top5']
    best=None
    def tests():
        for width,n in [(64,32),(128,16),(192,10),(256,6),(320,4)]:
            yield str(width),n,dict(width=width)
        yield 'linear',0,dict(width=192)
        yield 'firm',10,dict(width=192,floor=1.)
        yield 'light',10,dict(width=192,floor=.25)
        yield 'low',10,dict(width=192,exp=1.35)
        yield 'bias',10,dict(width=192,correct=1.)
        yield 'matched',10,dict(width=192,correct=1.,exp=1.35)
        yield 'match128',16,dict(width=128,correct=1.,exp=1.35)
        yield 'match256',6,dict(width=256,correct=1.,exp=1.35)
        yield 'both',10,dict(width=192,which="both")
        yield 'tail',10,dict(width=192,nneg=12)
    for key,num,params in tests():
        p,freq,result=policy(a,mag,sd,x,b,y,**params)
        p.update(ratio.encode(result,num))
        scr=z*p['gain']
        standardized=scr/scr.std(1,keepdim=True)
        effect=ratio.score_ratio(standardized,p,4.)
        log("probe",tag,key)
        for g,f in [(.2,.5),(.35,.5),(.5,.5),(.35,.25)]:
            pred=standardized-freq*f+g*effect
            label=tag+key+'g'+str(g)+'f'+str(f)
            hit=pair(label,ref,pred)
            pick=(int((hit[:,0]==s.y[dev]).sum()),int((hit==s.y[dev,None]).any(1).sum()))
            if best is None or pick>best[0]:
                c=dict(cfg,strength=g,upper=4.)
                par=dict(p,freq=freq*f)
                size=audit_bytes(c,d,par)+os.path.getsize('combined.py')+65536
                if size<=64*2**20:
                    print('eligible',label,size)
                    opts=dict(likelihood=params,strength=g,freq=f,rank=num)
                    best=pick,label,c,par,hit,opts
        del result,effect,p
    pick,label,c,p,hit,opts=best
    print("selected",pick,label)
    assert np.array_equal(hit,ranks(combined.rank(z*p['gain'],p,c)))
    output("trial"+tag,"combined.py",c,d,p)
    np.savez_compressed(tag+'-expected.npz',row=dev,top5=hit)
    with open(tag+'-recipe.json','x') as f:json.dump(dict(recipe=recipe,post=opts),f,indent=1)
    log("archived",tag)
if __name__=='__main__':
    # The label is a study name. Hyperparameters are supplied explicitly.
    tag=sys.argv[1]
    lam,shape=sys.argv[2:4]
    beta,pos,g0,g1=map(float,sys.argv[4:8])
    trial(tag,dict(lam=float(lam),shape=shape,beta=beta,pos=pos,g0=g0,g1=g1,degree=int(sys.argv[8])))
