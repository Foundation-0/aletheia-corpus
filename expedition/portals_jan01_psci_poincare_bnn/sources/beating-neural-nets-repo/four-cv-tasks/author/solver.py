"""Regularized least squares, including closed form per-class hard example weights.

G = X.T X + reg I, A = chol(G)^(-1), Z = X A.T
For selected training points S, the extra quadratic penalty (X_S w).T D (X_S w)
gives coefficients c = (I + D Z_S Z_S.T)^(-1) y_S, w = A.T Z_S.T c.
S contains every positive. D is nonnegative diagonal. No iterative loss minimization.
"""
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np
import torch
from torch.nn import functional as F
from build import D,WIDTH,F_SCALE,ids
import dataio
from quant import unpack6

START=time.monotonic()
def log(*args):
    print('%.2f'%(time.monotonic()-START),*args,flush=True)

def parallel(fn):
    def work(g):
        with torch.cuda.device(g),torch.no_grad():
            result=fn(g)
            torch.cuda.synchronize()
            return result
    with ThreadPoolExecutor(2) as pool:
        return list(pool.map(work,range(2)))

class Data:
    def __init__(self,stage):
        keys=['base','extra'] if stage=='full' else [stage]
        self.shards=[]
        off=0
        for key in keys:
            for g in range(2):
                src=np.memmap('%s%d.cache'%(key,g),np.uint8,'c').reshape(-1,WIDTH)
                self.shards.append((off,src))
                off+=len(src)
        self.total=off
        ix=dataio.index()
        rows=ids(stage=='full')
        if stage=='small':
            rows=np.concatenate([ix['fit'][:65536],ix['dev']])
        assert len(rows)==off
        self.n=len(rows) if stage=='full' else len(rows)-len(ix['dev'])
        self.y=torch.as_tensor(ix['y'][rows[:self.n]],device='cuda',dtype=torch.long)
        self.counts=self.y.bincount(minlength=1000)
        self.test=None
        if stage!='full':
            self.test=torch.as_tensor(ix['y'][rows[self.n:]],device='cuda',dtype=torch.long)
        log('cached train rows',self.n,'total rows',off)

    def blocks(self,start,end,bs=8192):
        for offset,src in self.shards:
            lo=max(start-offset,0)
            hi=min(end-offset,len(src))
            for j in range(lo,hi,bs):
                arr=src[j:min(j+bs,hi)]
                a=torch.as_tensor(np.asarray(arr),device='cuda')
                yield offset+j,unpack6(a).half().mul_(1./F_SCALE)

def crossprod(data):
    # Sum two independent sample partitions, center by training means only.
    n=data.n
    def worker(g):
        G=torch.zeros((D,D),device='cuda')
        B=torch.zeros((D,1000),device='cuda')
        y=data.y.to(g)
        for i,x in data.blocks(g*n//2,(g+1)*n//2):
            t=F.one_hot(y[i:i+len(x)],1000).half()
            B+=torch.mm(x.T,t,out_dtype=torch.float)
            for j in range(0,D,24576):
                G[j:j+24576]+=torch.mm(x[:,j:j+24576].T,x,out_dtype=torch.float)
        return G,B
    (G,B),(G1,B1)=parallel(worker)
    log('partial Gram')
    for i in range(0,D,8192):
        G[i:i+8192]+=G1[i:i+8192].to(0)
    B+=B1.to(0)
    del G1,B1
    mean=B.sum(1)/n
    B-=mean[:,None]*data.counts
    for i in range(0,D,8192):
        G[i:i+8192]-=(mean[i:i+8192,None]*n)*mean
    scale=G.diagonal().mean().item()
    assert 0<scale<1.1*n/D
    log('centered',scale)
    torch.cuda.empty_cache()
    return G,B,mean,scale

def factor(G,reg,block=10240):
    """In-place blocked Cholesky, then explicitly invert L in row panels."""
    G.diagonal().add_(reg)
    dim=len(G)
    I=torch.eye(block,device=G.device)
    for i in range(0,dim,block):
        j=i+block
        tile=G[i:j,i:j]
        L=torch.linalg.cholesky(tile)
        T=torch.linalg.solve_triangular(L,I[:len(L),:len(L)],upper=False)
        tile.copy_(T)
        if j>=dim:break
        down=G[j:,i:j]
        U=(down.half()@T.T.half())
        down.copy_(U)
        for p in range(j,dim,block):
            q=min(p+block,dim)
            G[p:q,j:q]-=torch.mm(U[p-j:q-j],U[:q-j].T,out_dtype=torch.float)
        del U
    torch.cuda.synchronize()
    log('factored')
    del down,tile,L,T,I
    torch.cuda.empty_cache()
    A=torch.zeros((dim,dim),device=G.device,dtype=torch.half)
    for i in range(0,dim,block):
        j=i+block
        A[i:j,i:j]=G[i:j,i:j]
        if i:
            tmp=G[i:j,:i].half()@A[:i,:i]
            torch.mm(-A[i:j,i:j],tmp,out=A[i:j,:i])
            del tmp
    torch.cuda.synchronize()
    log('inverse',int(torch.cuda.max_memory_allocated()/2**20),'MiB peak')
    return A

def whiten(A,B,mean,data,reg):
    # Split by feature, so each GPU can compute one half of the same local kernel.
    n=data.n
    std=(.65/(D*reg))**.5
    step=std/14
    def worker(g):
        T=A[g*(D//2):(g+1)*(D//2)].to(g)
        m=mean.to(g)
        base=torch.mm(T,B.to(g).half(),out_dtype=torch.float)
        Z=torch.empty((n,D//2),device='cuda',dtype=torch.int8)
        logits=torch.empty((n,1000),device='cuda',dtype=torch.float16)
        h=torch.empty(n,device='cuda')
        for i,x in data.blocks(0,n,4096):
            a=(x-m.half()).half()
            z=a@T.T
            h[i:i+len(z)]=torch.linalg.vector_norm(z,dim=1,dtype=torch.float32).square()
            logits[i:i+len(z)]=z@base.half()
            Z[i:i+len(z)]=z.div_(step).round_().clamp_(-127,127).char()
            del a,z
        return Z,logits,h
    (u,l,h),(v,r,s)=parallel(worker)
    pred=l.float()+r.to(0)
    h+=s.to(0)
    log('white',step,'leverage',h.mean().item())
    return [u,v],pred,h,step

def select(pred,h,data,negatives,margin,competition=0.):
    n=data.n
    y=data.y
    cols=torch.arange(n,device='cuda')
    true=pred[cols,y]-h
    pred[cols,y]=0
    sig=pred.std(0).clamp(min=1.e-9)
    # Approximate leave-one-out true score by removing the self contribution.
    priority=(true/sig[y]).clamp_(-1,12)
    pred.div_(sig)
    if competition:
        # Also compare with the strongest competing vote for each image.
        peak=pred.amax(1).clamp(2,14)
        priority=(1.-competition)*priority+competition*torch.maximum(priority,peak)
    pred-=margin*priority[:,None]
    pred[cols,y]=-100.
    # Exact inclusion of every positive (pad to max class size with zero weight).
    pc=int(data.counts.max())
    pos=torch.zeros((1000,pc),device='cuda',dtype=torch.long)
    counts=data.counts
    order=y.argsort(stable=True)
    j=cols-(counts.cumsum(0)-counts)[y[order]]
    pos[y[order],j]=order
    mask=(torch.arange(pc,device='cuda')<counts[:,None]).float()
    top=[]
    for a in pred.T.split(64):
        top.append(a.contiguous().topk(negatives,dim=1).indices)
    log('selected',pc,negatives,float(priority.mean()))
    return torch.cat([pos,torch.cat(top)],dim=1),mask

def solve_selected(Z,step,ind,mask,configs,taper=0.):
    # Each config is (positive increment, negative increment, number of negatives).
    pc=mask.shape[1]
    k=ind.shape[1]
    bs=min(16,max(1,32768//k))
    W=torch.empty(len(configs),1000,D,device='cuda')
    def shard(g,j):
        ix=ind[j:j+bs].to(g)
        z=Z[g][ix].half()
        K=torch.bmm(z,z.transpose(1,2),out_dtype=torch.float)
        return z,K
    def cov(g,j):
        with torch.cuda.device(g),torch.no_grad():
            z,K=shard(g,j)
            torch.cuda.synchronize()
            return z,K
    with ThreadPoolExecutor(1) as pool:
        for j in range(0,1000,bs):
            fut=pool.submit(cov,1,j)
            u,K=shard(0,j)
            v,R=fut.result()
            K+=R.to(0)
            K*=step**2
            allcoef=[]
            for wp,wn,count in configs:
                e=pc+count
                P=mask[j:j+bs]
                diag=F.pad(P*wp,(0,count),value=wn)
                if taper:
                    # The first negatives have the highest estimated confusion.
                    ranks=torch.linspace(1.,-1.,count,device='cuda')
                    diag[:,pc:]*=1.+taper*ranks
                w=diag.sqrt().unsqueeze(2)
                t=F.pad(P,(0,count)).unsqueeze(2)/wp**.5
                H=K[:,:e,:e]*w*w.transpose(1,2)
                H.diagonal(dim1=1,dim2=2).add_(1.)
                L,info=torch.linalg.cholesky_ex(H)
                coef=torch.cholesky_solve(t,L)*w
                allcoef.append(F.pad(coef.squeeze(2),(0,k-e)))
                del L,H
            C=torch.stack(allcoef,1).half()
            for g,z in enumerate((u,v)):
                b=torch.bmm(C.to(g),z,out_dtype=torch.float)
                W[:,j:j+bs,g*(D//2):(g+1)*(D//2)]=b.transpose(0,1).to(0)*step
            del u,v,K,R
            if j%(bs*32)==0:log('processed classes',j)
    return W

def scores(data,mean):
    assert data.test is not None
    return torch.cat([(x.float()-mean).half() for _,x in data.blocks(data.n,data.total)])

def mine(Z,step,ind,weights,h,data,cfg):
    """Another independent ranking of confusing negatives after one weighted fit.
    Remove the estimated contribution of each selected point to its own score.
    """
    wp,wn,count=cfg
    n=data.n
    def worker(g):
        t=weights[0,:,g*(D//2):(g+1)*(D//2)].to(g).half()
        pred=torch.empty(n,1000,device='cuda',dtype=torch.half)
        for i in range(0,n,8192):
            pred[i:i+8192]=(Z[g][i:i+8192].half()*step)@t.T
        return pred
    left,right=parallel(worker)
    pred=left.float()+right.to(0)
    del left,right
    y=data.y
    cols=torch.arange(n,device='cuda')
    neg=ind[:,-count:]
    negatives=torch.arange(1000,device='cuda')[:,None]
    pred[neg,negatives]*=1.+wn*h[neg]
    pred[cols,y]*=1.+wp*h
    return pred

def train(data,lam,configs,margin=.4,first=None,competition=0.,taper=0.):
    G,B,mean,scale=crossprod(data)
    reg=scale*lam
    A=factor(G,reg)
    del G
    torch.cuda.empty_cache()
    Z,pred,h,step=whiten(A,B,mean,data,reg)
    if first:
        ind,mask=select(pred,h,data,first[2],.4)
        del pred
        torch.cuda.empty_cache()
        weights=solve_selected(Z,step,ind,mask,[first])
        pred=mine(Z,step,ind,weights,h,data,first)
        del weights
        log('rescored')
    ind,mask=select(pred,h,data,max(v[2] for v in configs),margin,competition)
    del pred,h
    torch.cuda.empty_cache()
    weights=solve_selected(Z,step,ind,mask,configs,taper)
    del Z
    torch.cuda.empty_cache()
    log('computed class weights')
    def coef(W0):
        W=torch.mm(A.T,W0.half(),out_dtype=torch.float)
        var=(W0.square().sum(0)-reg*W.square().sum(0))
        assert var.min().item()>0
        return W,var.sqrt()
    plain=coef(torch.mm(A,B.half(),out_dtype=torch.float)) if data.test is not None else None
    return A,mean,plain,[coef(w.T) for w in weights]
