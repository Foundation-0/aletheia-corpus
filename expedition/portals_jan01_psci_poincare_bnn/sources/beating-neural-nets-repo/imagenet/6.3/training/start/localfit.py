"""One fit-only estimator on the new image statistics and several dev contrasts."""
from basis import *
import copy
import recognizer

def build(recipe,final):
    name=recipe['name']
    cfg,d=t.load(name+'.pt',weights_only=True,map_location='cpu')
    assert cfg['k']==1248 and d['mu'].shape==(1248,96)
    H,q=train_system(name,recipe['lam'],final)
    w=solve_at(H,recipe['beta'],recipe['positive'],tuple(recipe['negative']),recipe['degree'])
    assert w.isfinite().all()
    a,mag,sd,z=compress(H.cache,H.mu,H.y,H.U,w)
    cnt=H.cnt.long().tolist()
    log("compressed",recipe)
    return cfg,d,H.y,cnt,q,a,mag,sd,z

def post(args,rec):
    cfg,d,y,cnt,q,a,mag,sd,z=args
    p,obs=postfit(a,mag,sd,z,y,**rec)
    return p,dict(cfg,**obs)
def make(exp=1.75,strength=0.,width=32,upper=4.,restore=0.,r=3,nneg=4,eta=1.5,freq=.5):
    return dict(exp=exp,upper=upper,restore=restore,width=width,r=r,nneg=nneg,strength=strength,eta=eta,freq=freq)
def test(tag,recipe,experiments):
    args=build(recipe,False)
    cfg,d,y,cnt,q,a,mag,sd,z=args
    ref=np.load('starter.npz')['top5']
    w=decision.expand(a)
    logits=mult(q,w.T)
    best=None
    for key,params in experiments.items():
        p,c=post(args,params)
        assert audit_bytes(c,d,p)+65536+os.path.getsize('recognizer.py')<=64*2**20
        score=decision.rank(logits*p['gain'],p,c)
        hit=pair(tag+key,ref,score)
        if key=="basic":ref=hit
        pick=(int((hit[:,0]==s.y[dev]).sum()),int((hit==s.y[dev,None]).any(1).sum()))
        if best is None or pick>best[0]:
            best=(pick,key,c,p,hit)
        log('post',key)
    pick,key,c,p,hit=best
    print('selected in probe',tag,pick,key)
    # These are candidates for verification. They do not enter the fixed refit.
    folder='trial'+tag
    output(folder,'recognizer.py',c,d,p)
    np.savez_compressed(tag+'-expected.npz',row=dev,top5=hit)
    with open(tag+'-recipe.json','x') as f:
        json.dump(dict(recipe=recipe,post=experiments[key]),f,indent=2)
    log("elapsed",tag)
def probes(tag,name,lam,beta,pos,neg1,neg2,degree):
    recipe=dict(name=name,lam=lam,beta=beta,positive=pos,negative=[neg1,neg2],degree=degree)
    recipes={'basic':make(),'simple':make(eta=0,freq=0),'weak':make(exp=1.),
             'middle':make(exp=1.35),'mild':make(eta=.75),'nofreq':make(freq=0.),'notable':make(eta=0.)}
    for label,extra in [('cen',{}),('sat',dict(upper=3.,restore=3.)),('both',dict(upper=8.,restore=6.)),
                        ('more',dict(width=48,r=4)),('less',dict(width=24,r=2)),
                        ('change',dict(exp=1.35)),('rm',dict(eta=0.))]:
        for g in [.2,.4]:
            recipes[label+str(g)]=make(strength=g,**extra)
    test(tag,recipe,recipes)
if __name__=='__main__':
    probes(*sys.argv[1:3],*map(float,sys.argv[3:8]),int(sys.argv[8]))
