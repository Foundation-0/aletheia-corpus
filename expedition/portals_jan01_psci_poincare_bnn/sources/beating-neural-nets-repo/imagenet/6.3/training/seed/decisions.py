"""Tests which keep the observation fixed."""
import lab as l
from lab import t,np,s,tick,span
import sys
t.set_grad_enabled(False)

def packed(w,bits=4):
    if bits>=16:return w
    # Per-class symmetric, clipped uniform, 15 levels
    k=(1<<(bits-1))-1
    mag=w.square().mean(0).sqrt()*(2.9 if bits==4 else 5.)/k
    return (w/mag).round().clamp(-k,k)*mag

def report(sc,name,out,vs='ridge'):
    pp=l.pred(sc)
    s.score(pp,out['row'],out.get(vs),key+' '+name)
    out[name]=pp

def debias(x,y,w,train=None):
    if train is None: train=t.mm(x,w.half(),out_dtype=t.float32)
    neg=train.scatter(1,y[:,None],0.)
    sigma=neg.std(0)
    high=neg.topk(len(y)//500,0).values.mean(0)
    return sigma,high
def calib(x,y,q,w,sigma,high,out,p):
    score=q.float()@w
    for a,val in [('std',sigma),('tail',high),('norm',w.norm(dim=0))]:
        for exp in [.5,1.,1.5]:
            report(score/val.pow(exp),p+a+str(exp),out)
    for name,v in [('std',sigma),('tail',high)]:
        for coef in [1.5,3.]:
            report(score-coef*v/v.mean()*sigma.mean(),p+'bias'+name+str(coef),out)

def hard_fit(x,y,L,neg,ap,an):
    # Class-dependent diagonal weights on positive and selected impostor rows.
    # Woodbury identity solves 1000 differently weighted least squares systems.
    pos=y.argsort().reshape(1000,-1)
    cols=t.cat([pos,neg],1)
    k=cols.size(1)
    z=t.cholesky_solve(x.float().T,L).T.half()
    w=[]
    for cc in cols.split(max(1,20000//k)):
        a=t.bmm(x[cc],z[cc].mT,out_dtype=t.float32)
        a.diagonal(dim1=1,dim2=2)[:,:pos.size(1)].add_(1/ap)
        a.diagonal(dim1=1,dim2=2)[:,pos.size(1):].add_(1/an)
        rhs=a.new_zeros(len(a),k,1)
        rhs[:,:pos.size(1)]=1+1/ap
        alpha=t.cholesky_solve(rhs,t.linalg.cholesky(a))
        w.append((z[cc].float().mT@alpha).squeeze(-1))
    return t.cat(w).T
def competition(x,y,q,L,w,out):
    train=t.mm(x,w.half(),out_dtype=t.float32)
    neg=train.scatter(1,y[:,None],-t.inf)
    for k in [1,10,50]:
        ids=neg.topk(k).indices
        label=t.zeros_like(train).scatter_(1,ids,-1/k).scatter_(1,y[:,None],1.)
        a=t.mm(x.T,label.half(),out_dtype=t.float32)
        v=t.cholesky_solve(a,L)
        report(q.float()@v,'contrast'+str(k),out)
        std,tail=debias(x,y,v)
        report((q.float()@v)/std,'stdcontrast'+str(k),out)
    nearest=neg.topk(256,dim=0).indices.T
    for dn,ap,an in [(0,8,1),(0,100,1),(128,8,4),(256,8,20)]:
        key=f'W{dn}-{ap}-{an}'
        v=hard_fit(x,y,L,nearest[:,:dn],ap,an)
        sc=q.float()@v
        report(sc,key,out)
        std,tail=debias(x,y,v)
        report(sc/std,key+'std',out)

def go(rank):
    t.cuda.set_device(rank)
    l.setup()
    ts=tick()
    name=sys.argv[1+rank]
    global key
    key=name
    data,cfg,mode,_=t.load(name+'.pt',weights_only=False,map_location='cpu')
    data=data.cuda()
    x,q=l.standard(data[16000:],data[:16000])
    y=t.tensor(s.y[l.rows[16000:16000+len(x)]],device='cuda')
    out={'row':l.rows[:16000]}
    for lam in [3.,1.,12.,36.]:
        w,L=l.solve(x,y,lam)
        sigma,high=debias(x,y,w)
        score=q.float()@w
        if lam==3:
            report(score,'ridge',out)
            for suf,v in l.conditional(x,y,q,score,L,len(x)//1000):
                report(l.rerank(score,v),suf,out)
            calib(x,y,q,w,sigma,high,out,'')
            competition(x,y,q,L,w,out)
        else:
            report(score,'R'+str(lam),out)
            for scale,n in [(sigma,'std'),(high,'high'),(w.norm(dim=0),'wn')]:
                report(score/scale,n+str(lam),out)
        report(q.float()@packed(w)/sigma,'4bit'+str(lam),out)
        print(name,'time',span(ts))
    np.savez(name+'dec.npz',**out)
if __name__=='__main__': t.multiprocessing.spawn(go,nprocs=2)
