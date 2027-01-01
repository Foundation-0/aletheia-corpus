"""Complete fit of a fixed single statistical classifier."""
from archive_u import *
import model_u as deploy
def fit_once(name,final,recipe,compression,tag=None):
    cfg,d=t.load(name+'.pt',weights_only=True,map_location='cpu')
    encode_u.pwidth=1+2*d['mu'].size(1)
    dim=cfg['k']*encode_u.pwidth
    assert dim%8==0 and dim<=245760
    ca,mu,y,cnt,q=dataset(final,name,dim)
    n=1281167 if final else 1245167
    assert len(y)==n
    H,idx=equations(ca,mu,y,cnt,recipe['lam'],recipe['shape'])
    beta=recipe['beta']
    w,coef,first=fixed(H,idx,beta,recipe['pos'],[recipe['g0'],recipe['g1']],recipe['degree'])
    assert w.isfinite().all()
    b=influence(H,idx,coef,first,beta)
    p,mag,W=disc(H.U,w,mu,**compression)
    del H,idx,coef,first
    assert t.equal(deploy.expand(p).T,W)
    log('compression checked',n,compression)
    z=allscore(ca,mu,[w,W])
    sd=radius(z[:,0],y)
    x=z[:,1].contiguous()*mag
    assert sd.min()>0 and x.isfinite().all() and b.isfinite().all()
    devx=None
    if not final:
        assert q is not None
        q=fit.unitblocks(arrays(False,name,dim)[0][:16000].cuda(),p['center'].float())
        devx=mult(q,W)*mag
    del z,ca
    parts=dict(z=x,y=y,sd=sd,b=b,mag=mag)
    if tag:
        assert not final
        t.save((cfg,d,p,parts,devx),tag+'.pt')
        log('saved fit',tag)
    return cfg,d,p,parts,devx
def make(bundle,options,path,source='model_u.py'):
    cfg,d,p,parts,devx=bundle
    post,extra=density(**parts,**options)
    cfg=dict(cfg,**extra)
    p=dict(p,**post)
    if devx is not None:
        assert np.array_equal(s.y[order[16000:]],parts['y'].cpu().numpy())
        z=devx/parts['sd']**options.get('exp',1.35)
        out=t.cat([deploy.rank(a,p,cfg) for a in z.split(512)])
        pair(path,np.load('starter.npz')['top5'].astype('i2'),out,detail=True)
    output(path,source,cfg,d,p)
    log('saved',path)
def prepare_fit(spec,final=False,tag=None):
    t.manual_seed(0);np.random.seed(0)
    return fit_once(spec['name'],final,spec['recipe'],spec['compression'],tag=tag)
if __name__=='__main__':
    spec=json.load(open(sys.argv[1]))
    tag=sys.argv[2]
    bundle=prepare_fit(spec,False,tag)
    make(bundle,spec['post'],tag)
