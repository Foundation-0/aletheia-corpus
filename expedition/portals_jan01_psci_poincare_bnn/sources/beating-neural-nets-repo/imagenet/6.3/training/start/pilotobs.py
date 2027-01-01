"""Same 64 per class and matched square observations in all pilots."""
from compete import *
import events as e

def judge64(raw,labels):
    mu=raw[16000:].float().mean(0)
    x=fit.unitblocks(raw[16000:],mu)
    q=fit.unitblocks(raw[:16000],mu)
    log("fit stage",len(x))
    cnt=t.bincount(labels,minlength=1000).float()
    assert (cnt==64).all()
    L=mult(x.T,x)
    g=lab.targets(labels)
    S=mult(x.T,g.half())
    w0=fit.adjust(fit.solve(L,S,2.),S,cnt,.65)
    score=mult(x,w0.half())
    base=ranks(predict(score,radius(score,labels),labels,mult(q,w0.half())))
    coeff,cts=strata(score,labels,cnt)
    idx=rivals(score,labels)[1]
    def vc(h):
        v=t.cholesky_solve(h,L)
        return support.adjust_center(w0,S,cnt,.65,v)
    Q=[];V=[]
    for a,c in zip(coeff.T,cts):
        r=(mult(x.T,(g*a[:,None]).half())-S*(c/cnt))/c.sqrt()
        Q.append(r)
        V.append(vc(r))
    w=constrained(w0,Q,V,[150.]*6)[0]
    n=vc(mult(x.T,t.zeros_like(g).scatter_(1,idx,1.).half()))
    res=[base]
    for u in [w,w-.1*unitshift(w,n)]:
        score=mult(x,u.half())
        res.append(ranks(predict(score,radius(score,labels),labels,mult(q,u.half()))))
    return res

def process(i,group,K,n):
    modes=group[i].split(',')
    if modes==['pass']:return
    pix=np.memmap("pix",mode='c',dtype='u1',shape=(len(order),288,288,3))
    assert os.path.getsize('pix')==pix.nbytes
    rgb=t.from_numpy(pix[:80000]).cuda()
    y=t.tensor(s.y[order[16000:80000]],device='cuda')
    log("input",i,modes)
    for mode in modes:
        t.cuda.manual_seed(0)
        cfg,d=e.learn(mode,K,n)
        axes,_=orig.prepare(cfg,rgb.device)
        data=t.empty((len(rgb),K*193),device='cuda',dtype=t.int8)
        finite=t.tensor(True,device='cuda')
        for j in range(0,len(rgb),48):
            a=e.observe(rgb[j:j+48],cfg,d,axes)
            finite&=a.isfinite().all()
            data[j:j+len(a)]=orig.code(a)
            if j in (0,6144,24576,49152) or j+48>=len(data):log("observe",mode,j+len(a))
        assert finite.item()
        pred=judge64(data,y)
        name="pilot_"+mode+str(K)+".npz"
        for key,p in zip(['plain','cov','hard'],pred):s.score(p,dev,name=mode+key)
        np.savez_compressed(name,row=dev,plain=pred[0],cov=pred[1],hard=pred[2])
        log('finish',mode,'GB',round(t.cuda.max_memory_allocated()/1e9,1))
        del data
if __name__=='__main__':
    group=sys.argv[1:3]
    K=int(sys.argv[3])
    both(process,group,K,int(sys.argv[4]))
    r=np.load('pilot_base'+str(K)+'.npz')
    for mode in (','.join(group)).split(','):
        if mode in ['pass','base']:continue
        y=np.load('pilot_'+mode+str(K)+'.npz')
        assert np.array_equal(y['row'],r['row']) and np.array_equal(y['row'],dev)
        for key in ['plain','cov','hard']:pair('obs'+mode+key+str(K),r[key],y[key],64000)
    log('end')
