"""Sufficient statistics, regularized discriminant, calibration, deployment."""
import sys,time,os,math,json,shutil
from concurrent.futures import ThreadPoolExecutor
import numpy as np
import torch as t
import sample as s
import lab,model
from lab import tick,span
t.set_grad_enabled(False)
t.manual_seed(0)
order=np.load('order.npy')
def dual(fn,*args):
    def f(i):
        t.set_grad_enabled(False)
        t.cuda.set_device(i)
        ans=fn(i,*args)
        t.cuda.synchronize()
        return ans
    with ThreadPoolExecutor(2) as pool: return list(pool.map(f,[0,1]))

def read(i,name,final):
    path=name+str(i)
    with open(path+'.json') as f:m=json.load(f)
    first,last,d=m['start'],m['stop'],m['dim']
    n=m['n']
    assert 0<n<=len(s.fit)
    assert first==(16000+n)*i//2 and last==(16000+n)*(i+1)//2
    raw=np.memmap(path+'.i8',mode='c',dtype='i1',shape=(last-first,d))
    dev=(16000 if i==0 and not final else 0)
    x=t.from_numpy(raw[dev:]).cuda()
    ids=order[first+dev:last]
    y=t.tensor(s.y[ids],device=x.device)
    total=t.zeros(d,device=x.device)
    # The center belongs to the observation. Keep it frozen at the fit value.
    for u in x[max(16000-first-dev,0):].split(4096):
        total+=u.float().sum(0)
    return x,y,total,n
def unitblocks(raw,mu):
    out=t.empty_like(raw,dtype=t.float16)
    for j in range(0,len(raw),2048):
        out[j:j+2048]=model.unit(raw[j:j+2048].float()-mu)
    return out
def gram(i,cache,center):
    x,y,_,_=cache[i]
    a=tick()
    mu=center.to(x.device)
    d=x.size(1)
    G=t.zeros((d,d),device=x.device).T
    S=t.zeros((d,1000),device=x.device)
    # Store the lower triangle in column-major order.
    for j in range(0,len(x),32768):
        u=unitblocks(x[j:j+32768],mu)
        target=lab.targets(y[j:j+len(u)]).half()
        S.add_(t.mm(u.T,target,out_dtype=t.float32))
        for k in range(0,d,16384):
            G.T[k:k+16384,k:].add_(t.mm(u[:,k:k+16384].T,u[:,k:],out_dtype=t.float32))
        del u
        if (j==0 or (j+32768)%262144==0 or j+32768>=len(x)):
            print('G',i,min(j+32768,len(x)),span(a),'peak GB',round(t.cuda.max_memory_allocated()/1e9,2))
    return G,S
def merge(arrays,retain):
    g,S=arrays[0]
    g1,S1=arrays[1]
    S+=S1.to(0)
    for i in range(0,len(g),4096):
        p=g.T[i:i+4096]
        p+=g1.T[i:i+4096].to(0)
        if retain:g1.T[i:i+4096].copy_(p)
    return g,S
def solve(G,S,lam):
    start=tick()
    G.diagonal().add_(lam)
    info=t.empty((),device=G.device,dtype=t.int32)
    t.linalg.cholesky_ex(G,out=(G,info))
    assert info.item()==0,info.item()
    z=t.linalg.solve_triangular(G,S,upper=False)
    w=t.linalg.solve_triangular(G.T,z,upper=True)
    rel=(G@(G.T@w)-S).norm().item()/S.norm().item()
    print('Cholesky',lam,span(start),'residual',rel)
    return w
def adjust(w,S,num,beta):
    if beta==0:return w
    # W = (X'X + lam I - beta S diag(1/n) S')^{-1} S
    # Apply Woodbury, with a 1000 x 1000 class Gram matrix.
    return w@t.linalg.inv(t.eye(1000,device=w.device)-beta*(S.T@w)/num[:,None])
def stats(i,cache,center,ws):
    x,y,_,_=cache[i]
    mu=center.to(x.device)
    w=t.cat([a.to(x.device,dtype=t.float16) for a in ws],1)
    sums=t.zeros(len(ws),1000,device=x.device,dtype=t.float64)
    sq=t.zeros_like(sums)
    for k in range(0,len(x),8192):
        u=unitblocks(x[k:k+8192],mu)
        a=t.mm(u,w,out_dtype=t.float32).view(len(u),len(ws),1000)
        a.scatter_(2,y[k:k+len(u),None,None].expand(-1,len(ws),-1),0.)
        sums+=a.sum(0)
        sq+=a.square().sum(0)
    return sums,sq

def compress(w,clip):
    step=w.square().mean(0).sqrt()*(clip/7.)
    u=(w/step).round_().clamp_(-7,7).T.contiguous().to(t.uint8)+7
    b=u[:,::2]+(u[:,1::2]<<4)
    return b,step

def archive(folder,cfg,d,center,b,gain):
    os.makedirs(folder,exist_ok=True)
    info=dict(center=center.cpu().contiguous(),packed=b.cpu(),gain=gain.cpu().clone())
    t.save((cfg,d,info),os.path.join(folder,'data.pt'))
    shutil.copyfile('model.py',os.path.join(folder,'model.py'))
    resident=4096+sum(x.untyped_storage().nbytes() for group in [d,info] for x in group.values())
    data=os.path.getsize(folder+'/data.pt')
    size=max(resident,data)+os.path.getsize(folder+'/model.py')+65536
    print('archive',folder,'resident',resident,'file',data,'total',size)
    assert size<=64*1024**2

def fit(name,out,lams,betas,exps,clips,final=False):
    start=tick()
    cfg,d=t.load(name+'.pt',map_location='cpu',weights_only=True)
    cache=dual(read,name,final)
    n=cache[0][3]
    assert n==cache[1][3]
    used=order[:16000+n] if final else order[16000:16000+n]
    assert np.array_equal(np.sort(order[:16000]),np.sort(s.dev))
    assert np.array_equal(np.sort(order[16000:]),np.sort(s.fit))
    if final:
        assert len(used)==len(s.y) and os.path.isfile('freeze.md') and os.path.isfile('dev.npz')
        assert all(len(arr)==1 for arr in (lams,betas,exps,clips))
    cnt=t.bincount(t.cat([a[1].to(0) for a in cache]),minlength=1000)
    assert np.array_equal(cnt.cpu().numpy(),np.bincount(s.y[used],minlength=1000))
    mu=(cache[0][2]+cache[1][2].to(0))/n
    print('load',name,len(used),len(mu),span(start))
    if not final:
        qraw=t.from_numpy(np.memmap(name+'0.i8',dtype='i1',mode='c',shape=(16000,len(mu)))).cuda()
        q=unitblocks(qraw,mu)
        del qraw
    grams=dual(gram,cache,mu)
    G,S=merge(grams,len(lams)>1)
    print('merged',span(start))
    num=cnt.float()
    row=order[:16000]
    pred={'row':row}
    ref=None
    best=-1
    def add(key,scores):
        nonlocal ref
        a=lab.pred(scores)
        pred[key]=a
        s.score(a,row,ref,key)
        if ref is None:ref=a
        return int((s.y[row]==a[:,0]).sum())
    for j,lam in enumerate(lams):
        if j>0:
            G.copy_(grams[1][0])
        w=solve(G,S,lam)
        ws=[adjust(w,S,num,b) for b in betas]
        combos=dual(stats,cache,mu,ws)
        sums,sq=[combos[0][a]+combos[1][a].to(0) for a in range(2)]
        sigma=((sq-sums.square()/len(used))/(len(used)-1)).clamp_min(1.e-20).sqrt().float()
        for ib,(beta,W) in enumerate(zip(betas,ws)):
            pre=f'r{lam:g}b{beta:g}'
            if not final:
                pure=q.float()@W
                add(pre+'raw',pure)
                add(pre+'fp',pure/sigma[ib]**exps[0])
            for clip in clips:
                b,step=compress(W,clip)
                if not final:
                    logits=t.mm(q,model.expand(b).T,out_dtype=t.float32)
                for ex in exps:
                    gain=step/sigma[ib]**ex
                    key=pre+f'c{clip:g}e{ex:g}'
                    if final:
                        archive('submission',cfg,d,mu,b,gain)
                        with open('full-fit.json','w') as f:
                            json.dump(dict(n=len(used),counts=cnt.tolist(),seed=0),f,indent=1)
                    else:
                        n1=add(key,logits*gain)
                        if n1>best:
                            best=n1
                            print('best',key,best)
                            archive(out,cfg,d,mu,b,gain)
        print('lambda done',lam,'elapsed',span(start),'peak GB',round(t.cuda.max_memory_allocated()/1e9,2))
        if not final:np.savez(out+'.npz',**pred)
    print('end',span(start))
def nums(q):return list(map(float,q.split(',')))
if __name__=='__main__':
    fit(sys.argv[1],sys.argv[2],*[nums(v) for v in sys.argv[3:7]],final=sys.argv[2]=='submission')
