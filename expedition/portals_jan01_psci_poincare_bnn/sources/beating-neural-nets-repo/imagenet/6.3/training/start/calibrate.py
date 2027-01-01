"""Inspect calibration with and without the conditional density model."""
from modes import fit_modes,density
from systems import *
def inputs(code):
    sd,z=t.load(code+'matrix.pt',map_location='cuda',weights_only=True)
    y=t.tensor(s.y[order[16000:]],device='cuda')
    assert os.path.getsize(code+'fit.f32')==4000*len(y)
    x=t.from_numpy(np.memmap(code+'fit.f32',mode='c',dtype='f4',shape=(len(y),1000))).cuda()
    return sd,z,y,x
def context(x,y,z,sd,p=1.75):
    g=sd**p
    a=z/g
    u=x/g
    u.scatter_(1,y[:,None],0.)
    u=u/u.std(1,keepdim=True)
    return u,a/a.std(1,keepdim=True),cal(x,y,sd,p)
def calibrate(key):
    sd,z,y,x=inputs(key)
    u,v,par=context(x,y,z,sd)
    base=orig.adjust(v,par)
    ref=ranks(base)
    s.score(ref,dev,name=key)
    for exp in [0.,.75,1.,1.35,1.75,2.25]:
        sc,sv,sp=context(x,y,z,sd,exp)
        a=sv-sp['freq']
        for k,r in [('r',sv),('f',a),('l',orig.adjust(sv,sp))]:
            pair(key+'power'+str(exp)+k,ref,r)
        del sc
    params=u.topk(12).indices
    for name,width,upper,restore,nneg,r in [
        ('censor',32,4.,0.,4,3),('sat',32,3.,3.,4,3),('full',32,8.,6.,4,3),
        ('many',32,4.,0.,12,3),('few',32,4.,0.,1,3),
        ('rich',64,4.,0.,4,5),('tiny',24,4.,0.,4,2),('manym',32,4.,0.,4,8)]:
        neg=params[:,:nneg]
        pr=fit_modes(u.clamp(-2,upper),y,neg,width,r,restore)
        ll=density(v.clamp(-2,upper),pr)[1]
        for alpha in [.15,.35,.6]:
            pair(key+'bayes'+name+str(alpha),ref,base+alpha*ll)
        pair(key+'skip'+name,ref,v-par['freq']+.35*ll)
        log(name)
    log('end',key)
if __name__=='__main__':
    for key in sys.argv[1:]:calibrate(key)
