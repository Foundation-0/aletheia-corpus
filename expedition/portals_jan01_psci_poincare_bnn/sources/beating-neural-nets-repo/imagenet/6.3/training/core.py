import sys
sys.path[:0]=['start','seed']
from ratiofit import *
import production as m
settings=json.load(open('start/fixed.json'))
def baseline(ca,mu,y,cnt,q,save=False):
    r=settings['recipe']
    H,idx=equations(ca,mu,y,cnt,r['lam'],r['shape'])
    w,coef,first=fixed(H,idx,r['beta'],r['pos'],[r['g0'],r['g1']],r['degree'])
    b=influence(H,idx,coef,first,r['beta'])
    if save:
        t.save((w,mu,coef,H.phi,idx,H.w0),'w.pt')
        save_tri(H.U,H.S,'u')
    return w,H,b,coef
def stats(H,w,b,q):
    ca,mu,y,cnt,U=H.cache,H.mu,H.y,H.cnt,H.U
    a,mag=packed(U,w)
    a['center']=mu
    ww=m.expand(a)
    v=allscore(ca,mu,[w,ww.T])
    sd=radius(v[:,0],y)
    assert sd.min()>0
    devz=mult(q,w.half())
    devx=mult(q,ww.T)*mag
    fp=v[:,0].contiguous()
    x=v[:,1].contiguous()*mag
    del v
    t.save(dict(x=x,fp=fp,b=b,y=y,sd=sd,devx=devx,devz=devz,mag=mag),'z.pt')
    ref=np.load('starter.npz')['top5'].astype('i2')
    for tag,z,d in [('two',x,devx),('float',fp,devz)]:
        par,cfg=final_parameters((a,t.ones_like(mag),sd,z,b,y,cnt,q),settings['post'])
        post=m.rank(d*par['gain'],par,cfg)
        hit=pair(tag,ref,post,detail=True)
        pair(tag+'raw',hit,d*par['gain'])
        print('own quantiles (sd units)',(z.gather(1,y[:,None]).flatten()/sd[y]).quantile(z.new_tensor([0.,.1,.5,.9,1.])))
        print('fit sd',sd.quantile(sd.new_tensor([.1,.5,.9])))
        print('dev peak',((d*par['gain'])/(d*par['gain']).std(1,True)).amax(1).quantile(z.new_tensor([.1,.5,.9])))
    log('done')
if __name__=='__main__':
    ca,mu,y,cnt,q=dataset(False,'localimage')
    w,H,b,c=baseline(ca,mu,y,cnt,q,True)
    stats(H,w,b,q)
