"""A rival-profile likelihood. No use of positive training response in estimation."""
from common import *

def setup():
    assert os.path.getsize("response.f32")==4*1000*len(order)
    a=t.from_numpy(np.memmap("response.f32",mode='c',dtype="f4",shape=(len(order),1000))).cuda()
    x=a[16000:]
    y=t.tensor(s.y[order[16000:]],device="cuda")
    x.scatter_(1,y[:,None],0.)
    x.div_(x.std(1,keepdim=True))
    v=a[:16000]
    p=seedstate('cuda')[2]
    z=v/v.std(1,keepdim=True)
    return x,y,z,p,orig.adjust(v,p)

def moments(x,y):
    c=t.bincount(y,minlength=1000).float()
    m=x.new_zeros((1000,1000))
    for i,a in enumerate(x.split(32768)):
        g=t.zeros(len(a),1000,device=x.device).scatter_(1,y[i*32768:i*32768+len(a),None],1.)
        m.add_(t.mm(g.T.half(),a.half(),out_dtype=t.float32))
    m=m/c[:,None]
    C=t.mm(x.T.half(),x.half(),out_dtype=t.float32)/len(x)
    return m,C,c

def weights(x,y):
    # Shrunk common within-class covariance and non-self conditional means.
    u=x.mean(0)
    v=(x-u)/x.std(0).clamp_min(.001)
    v.scatter_(1,y[:,None],0.)
    M,C,n=moments(v,y)
    M.diagonal().zero_()
    A=C-(M.T*n)@M/len(y)
    A.diagonal().add_(.25)
    P=t.linalg.inv(A)
    P=P/P.diag()
    w=t.linalg.solve(A,M.T)
    w=w-P*w.diag()
    w.diagonal().zero_()
    P.diagonal().zero_()
    # If others are explained by null covariance with the candidate, remove that direction.
    return u,x.std(0).clamp_min(.001),w,P,M.T

def experiment():
    x,y,z,p,base=setup()
    b=ranks(base)
    s.score(b,dev,name="starter matched")
    log("responses")
    plain=z-p['freq']
    pair("nofreqtab",b,z)
    pair("notab",b,plain)
    def report(k,v):
        pair("lk"+k,b,v)
    for kind,h in [('z',lambda x:x),('p',lambda x:x.sub(1.5).clamp_(0,4)),('h',lambda x:x.sub(3.).clamp_(0,3))]:
        u,sd,w,P,M=weights(h(x),y)
        q=(h(z)-u)/sd
        # Exclude each candidate's own coordinate. Compare the conditional log
        # likelihood of its competitors to the cost under a common null model.
        ll=q@w
        corr=q@P
        eng=(w*M).sum(0)
        print(kind,'mean energy',eng.mean().item(),'ll sd',ll.std().item(),'P sd',corr.std().item())
        for step in [.25,.75]:
            report(kind+'g'+str(step),plain+step*(ll-.5*eng)/5)
            report(kind+'c'+str(step),plain+step*((ll-.5*eng)/5+corr))
            report(kind+'b'+str(step),base+step*((ll-.5*eng)/5+corr))
        # Signed direction on the simplex of labels. Ignore shared affinity.
        anti=(w-w.T)
        for step in [.1,.3]:
            report(kind+'a'+str(step),plain+step*(q@anti))
        log(kind)
    # Conditional event-count model, tail threshold defined for a single photograph.
    for k in [5,32]:
        ii=x.topk(k).indices
        art=t.bincount((y[:,None]*1000+ii).flatten(),minlength=1000000).view(1000,1000)
        expect=t.bincount(y)[:,None]*art.sum(0)/len(y)
        ll=((art+4)/(expect+4)).log()
        ll.diagonal().zero_()
        v,h=z.topk(k)
        binned=t.zeros_like(z).scatter_(1,h,1.)
        m=(ll-ll.T)
        for scale in [.125,.3]:
            report('evt'+str(k)+'u'+str(scale),plain+scale*(binned@ll.T))
            report('evt'+str(k)+'d'+str(scale),plain+scale*(binned@m.T))
    log("end")
if __name__=='__main__':experiment()
