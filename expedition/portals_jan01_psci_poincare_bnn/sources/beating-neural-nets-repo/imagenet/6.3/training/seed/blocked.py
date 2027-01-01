"""An upper triangular Cholesky solve for a discriminant too big for one GPU."""
import json,sys,time,os
from pathlib import Path
import torch as t
import numpy as np
from lab import tick,span,pred,targets
from fit import dual,order,unitblocks,adjust
from fieldfit import read,extra,moment,pick,archive
import deployed as M
import sample as s
t.set_grad_enabled(False)
t.manual_seed(0)
B=16384

def strips(i,cache,mu):
    x,y,_,_=cache[i]
    mu=mu.to(i)
    d=x.size(1)
    start=tick()
    # Each stripe starts on a square diagonal block, then continues to the right.
    G=[t.zeros((min(B,d-j),d-j),device='cuda') for j in range(0,d,B)]
    S=t.zeros(d,1000,device='cuda')
    for k in range(0,len(x),24576):
        z=unitblocks(x[k:k+24576].cuda(),mu)
        S.add_(t.mm(z.T,targets(y[k:k+len(z)]).half(),out_dtype=t.float32))
        for j,a in enumerate(G):
            r=z[:,j*B:]
            a.add_(t.mm(r[:,:B].T,r,out_dtype=t.float32))
        del z,r
        if k==0 or (k+24576)%196608==0 or k+24576>=len(x):
            print('gram',i,k,span(start),'peak GB',t.cuda.max_memory_allocated()/1.e9)
    return G,S

def combine(blocks):
    # Alternate resident devices for the final triangular matrix.
    G=[]
    S=blocks[0][1]+blocks[1][1].to(0)
    for j in range(len(blocks[0][0])):
        k=j%2
        a,b=blocks[k][0][j],blocks[1-k][0][j]
        for p in range(0,len(a),2048):a[p:p+2048].add_(b[p:p+2048].to(k))
        G.append(a)
        blocks[1-k][0][j]=None
        del b
    return G,S
def sync():
    t.cuda.synchronize(0)
    t.cuda.synchronize(1)

def penalty(G,S,cnt,power,scope):
    if not power:return t.ones(len(S),device=S.device)
    total=t.cat([a[:,:len(a)].diagonal().to(0) for a in G]).clamp_min_(1.e-5)
    between=(S.square()/cnt[None,:]).sum(1)
    ratio=(between/total)*(cnt.sum()/len(cnt))
    if scope=='word':
        ratio=ratio.view(-1,193).mean(1,True).expand(-1,193).flatten()
    elif scope=='dimension':
        ratio=ratio.view(-1,193).mean(0,True).expand(len(ratio)//193,-1).flatten()
    print('effect',ratio.quantile(S.new_tensor([0.,.1,.5,.9,1.])).tolist())
    return (ratio/ratio.median()).clamp(.3,5.).pow(-power)

def factor(G,reg):
    start=tick()
    for j,a in enumerate(G):
        n=len(a)
        h=j*B
        d=a[:,:n]
        d.diagonal().add_(reg[h:h+n].to(a.device))
        # U_jj from the current Schur complement, then U_j,k.
        u=t.linalg.cholesky(d,upper=True)
        d.copy_(u)
        del d
        for k in range(n,a.size(1),B):
            a[:,k:k+B]=t.linalg.solve_triangular(u.T,a[:,k:k+B],upper=False)
        if j+1<len(G):
            views={j%2:a,(1-j%2):a.to(1-j%2)}
            for k,b in enumerate(G[j+1:],j+1):
                v=views[k%2][:,(k-j)*B:]
                b.addmm_(v[:,:len(b)].T,v,alpha=-1.)
            del views,v
        if j%4==0 or j==len(G)-1:
            sync()
            print('chol',j,len(G),span(start),t.cuda.max_memory_allocated()/1.e9)
    return G

def solve(U,S):
    # U^T z = S, U W = z.
    x=S.clone()
    for j,a in enumerate(U):
        h=j*B
        n=len(a)
        v=a.to(0)
        w=t.linalg.solve_triangular(v[:,:n].T,x[h:h+n],upper=False)
        x[h:h+n].copy_(w)
        if h+n<len(x):x[h+n:].addmm_(v[:,n:].T,w,alpha=-1.)
        del v
    for j in reversed(range(len(U))):
        a=U[j]
        h=j*B
        n=len(a)
        v=a.to(0)
        if h+n<len(x):x[h:h+n].addmm_(v[:,n:],x[h+n:],alpha=-1.)
        x[h:h+n].copy_(t.linalg.solve_triangular(v[:,:n],x[h:h+n],upper=True))
        del v
    return x

def residual(U,W,S):
    z=t.zeros_like(S)
    for j,a in enumerate(U):
        v=a.to(0)
        h=j*B
        z[h:].addmm_(v.T,v@W[h:])
        del v
    return float((z-S).norm()/S.norm())

def pack2(w,U,coefficient=1.,step=1024,bits=2,local=False):
    # Estimate the rounding errors in upper triangular coordinates.
    levels=1<<(bits-1)
    mag=w.square().mean(0).sqrt()*coefficient
    global_step=mag
    if local:
        assert bits==2
        rms=w.view(-1,193,1000).square().mean(1).sqrt()
        scale=(rms*coefficient/mag).clamp(.35,3.).T.contiguous().half()
        mag=mag*scale.float().T.repeat_interleave(193,0)
    q=t.empty_like(w)
    for j in reversed(range(len(U))):
        v=U[j].to(0)
        h=j*B; n=len(v)
        rhs=v[:,n:]@(w[h+n:]-q[h+n:]) if h+n<len(w) else t.zeros_like(w[h:])
        for st in reversed(range(0,n,step)):
            en=min(n,st+step)
            dv=t.linalg.solve_triangular(v[st:en,st:en],rhs[st:en],upper=True)
            r=slice(h+st,h+en)
            size=mag[r] if local else mag
            q[r]=(((w[r]+dv)/size).floor().clamp_(-levels,levels-1)+.5)*size
            if st:rhs[:st].addmm_(v[:st,st:en],w[r]-q[r])
        del v,rhs
    if bits==3:
        from fieldfit import pack3
        return pack3((q/mag+3.5).round_().to(t.uint8).T.contiguous()),mag
    b=(q/mag+1.5).round_().to(t.uint8).T.contiguous().view(1000,4,-1)
    low=b[:,0]+(b[:,1]<<2)+(b[:,2]<<4)+(b[:,3]<<6)
    return low[:,None],((global_step,scale) if local else mag)

def train(name,out,lam,prior,scope,betas,powers,coeffs,policies):
    final=(out=='submission')
    ts=tick()
    cfg,d=t.load(name+'.pt',weights_only=True,map_location='cpu')
    cache=dual(read,name,final)
    n=cache[0][3]
    assert n==cache[1][3]
    if final:
        assert Path('dev.npz').is_file() and Path('freeze.md').is_file() and n==len(s.fit)
        assert all(len(a)==1 for a in (betas,powers,coeffs,policies))
    assert np.array_equal(np.sort(order[:16000]),np.sort(s.dev))
    assert np.array_equal(np.sort(order[16000:]),np.sort(s.fit))
    y=t.cat([x[1].to(0) for x in cache])
    assert np.array_equal(y.cpu().numpy(),s.y[order[(0 if final else 16000):n+16000]])
    cnt=t.bincount(y,minlength=1000)
    mu=(cache[0][2]+cache[1][2].to(0))/n
    print('read',n,len(y),len(mu),span(ts))
    if not final:
        raw=np.memmap(name+'0.i8',mode='c',dtype='i1',shape=(16000,len(mu)))
        q=unitblocks(t.from_numpy(raw).cuda(),mu)
        del raw
    G,S=combine(dual(strips,cache,mu))
    sync()
    print('merged',span(ts))
    U=factor(G,lam*penalty(G,S,cnt.float(),prior,scope))
    W=solve(U,S)
    print('solve',span(ts),'residual',residual(U,W,S))
    ws=[adjust(W,S,cnt.float(),b) for b in betas]
    vals=dual(moment,cache,mu,ws,False)
    a,b=[vals[0][i]+vals[1][i].to(0) for i in range(2)]
    sigma=((b-a.square()/len(y))/(len(y)-1)).sqrt().float()
    print('calibrated',span(ts))
    ref=None
    row=order[:16000]
    ranks={'row':row}
    best=-1
    def report(key,v):
        nonlocal ref
        p=pred(v)
        ranks[key]=p.astype(np.int16)
        s.score(p,row,ref,key)
        if ref is None:ref=p
        return int((s.y[row]==p[:,0]).sum())
    for i,(beta,w) in enumerate(zip(betas,ws)):
        if not final:
            a=q.float()@w
            report(f'b{beta:g}raw',a)
            report(f'b{beta:g}fp',a/sigma[i]**powers[0])
        for c in coeffs:
            packed,mag=pack2(w,U,c)
            info=dict(center=mu,packed=packed)
            z=M.expand(info)
            gains=[mag/sigma[i]**p for p in powers]
            if not final:
                logits=t.mm(q,z.T,out_dtype=t.float32)
                report(f'b{beta:g}c{c:g}raw',logits*mag)
            if any(r or e for r,e in policies):
                neg=t.cat([v.to(0) for v in dual(pick,cache,mu,z,gains)])
            for j,(p,gain) in enumerate(zip(powers,gains)):
                if any(r or e for r,e in policies):
                    freq,tab=extra(y,neg[:,j])
                for r,e in policies:
                    key=f'b{beta:g}c{c:g}p{p:g}f{r:g}t{e:g}'
                    par=dict(info,gain=gain)
                    if r or e:par.update(freq=r*freq)
                    if e:par.update(table=tab,eta=mu.new_tensor(e/(16*9)))
                    if final:
                        archive('submission',cfg,d,par)
                        with open('full-fit.json','w') as f:
                            json.dump(dict(n=len(y),counts=cnt.tolist(),seed=0),f,indent=1)
                    else:
                        ok=report(key,M.adjust(logits*gain,par))
                        if ok>best:
                            print('best',key,ok)
                            archive(out,cfg,d,par)
                            best=ok
            print('time',span(ts),'peak GB',t.cuda.max_memory_allocated()/1e9)
        if not final:np.savez_compressed(out+'.npz',**ranks)
    print('done',span(ts))

if __name__=='__main__':
    from fit import nums
    train(sys.argv[1],sys.argv[2],float(sys.argv[3]),float(sys.argv[4]),sys.argv[5],
          nums(sys.argv[6]),nums(sys.argv[7]),nums(sys.argv[8]),[nums(x) for x in sys.argv[9:]])
