"""Centered multiclass ridge and Fisher discriminants via block Cholesky solves."""
import argparse
import json
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
import torch
from choice.packing import unpack
from dataio import index
from extract import paths, subset, feature_id
import training_store

BLOCK = 6144


def open_cache(part,rank):
    store = training_store.PackedRows(part,rank)
    return store,store.labels


def feed(data, labels, device, batch):
    for lo in range(0,len(data),batch):
        x = data.tensor(lo,lo+batch,device)
        y = torch.from_numpy(labels[lo:lo+batch]).to(device)
        yield lo,x,y


def covariance(rank,parts):
    torch.cuda.set_device(rank)
    device = torch.device('cuda',rank)
    d = open_cache(parts[0],rank)[0].out_dim
    G = torch.zeros((d,d),device=device)
    sums = torch.zeros((d,1000),device=device)
    counts = np.zeros(1000,dtype=np.int64)
    t = time.monotonic()
    for part in parts:
        data,y = open_cache(part,rank)
        counts += np.bincount(y,minlength=1000)
        for lo,x,target in feed(data,y,device,3072):
            hot = x.new_zeros((len(x),1000))
            hot.scatter_(1,target[:,None],1.)
            sums += torch.mm(x.T,hot,out_dtype=torch.float32)
            for i in range(0,d,BLOCK):
                hi = min(i+BLOCK,d)
                G[i:hi,:hi] += torch.mm(x[:,i:hi].T,x[:,:hi],out_dtype=torch.float32)
            if lo%153600==0:
                torch.cuda.synchronize(device)
                print('covariance',rank,part,lo,round(time.monotonic()-t,2))
    torch.cuda.synchronize(device)
    return G,sums,counts


def statistics(parts):
    t = time.monotonic()
    with ThreadPoolExecutor(max_workers=2) as pool:
        fs = [pool.submit(covariance,j,parts) for j in range(2)]
        G,sums,counts = fs[0].result()
        other,s2,n2 = fs[1].result()
    counts += n2
    n = counts.sum()
    sums += s2.to(G.device)
    d = G.shape[0]
    mean = sums.sum(1)/n
    prior = torch.from_numpy(counts/n).to(G.device,dtype=torch.float32)
    B = (sums/n - mean[:,None]*prior) * prior.rsqrt()
    # Stage bounded, contiguous row slabs through host memory. This also
    # establishes completion on both devices before releasing either source.
    for i in range(0,d,768):
        hi = min(d,i+768)
        edge = min(d,((i//BLOCK)+1)*BLOCK)
        g = G[i:hi,:edge]
        slab = other[i:hi,:edge].contiguous().cpu().to(G.device)
        g.add_(slab).div_(int(n))
        g.addcmul_(mean[i:hi,None],mean[None,:edge],value=-1.)
    torch.cuda.synchronize(G.device)
    torch.cuda.synchronize(other.device)
    del other,fs
    torch.cuda.empty_cache()
    print('combined covariance',n,d,round(time.monotonic()-t,2))
    return G,B,mean,prior,counts


def factor(G,reg,exponent):
    # Schur complements keep individual LAPACK / cuBLAS operands indexable.
    t = time.monotonic()
    A = torch.empty_like(G,device='cuda:1')
    for j in range(0,len(G),768):
        A[j:j+768].copy_(G[j:j+768].cpu())
    torch.cuda.synchronize(A.device)
    A.diagonal().add_(reg * G.diagonal().clamp_min(.02).pow(exponent).to(A.device))
    d = len(A)
    for i in range(0,d,BLOCK):
        hi = min(i+BLOCK,d)
        L = torch.linalg.cholesky(A[i:hi,i:hi].contiguous())
        A[i:hi,i:hi] = L
        if hi==d:
            break
        col = torch.linalg.solve_triangular(L,A[hi:,i:hi].T.contiguous(),upper=False).T
        A[hi:,i:hi] = col
        for j in range(hi,d,BLOCK):
            end = min(j+BLOCK,d)
            A[j:end,hi:end].addmm_(col[j-hi:end-hi],col[:end-hi].T,alpha=-1.)
    torch.cuda.synchronize(A.device)
    print('Cholesky',reg,exponent,round(time.monotonic()-t,2))
    return A


def triangular(L,B,transpose=False):
    out = torch.empty_like(B)
    d = len(L)
    blocks = list(range(0,d,BLOCK))
    if transpose:
        blocks.reverse()
    for i in blocks:
        hi = min(i+BLOCK,d)
        rhs = B[i:hi]
        if transpose and hi<d:
            rhs = torch.addmm(rhs,L[hi:,i:hi].T,out[hi:],alpha=-1.)
        if not transpose and i:
            rhs = torch.addmm(rhs,L[i:hi,:i],out[:i],alpha=-1.)
        diag = L[i:hi,i:hi]
        if transpose:
            diag = diag.T
        out[i:hi] = torch.linalg.solve_triangular(diag.contiguous(),rhs,upper=transpose)
    return out


def solve(G,B,reg,exponent):
    L = factor(G,reg,exponent)
    v = triangular(L,triangular(L,B.to(L.device)),transpose=True)
    # The random inverse-factor probes estimate individual regression leverages.
    gen = torch.Generator(device=L.device).manual_seed(0)
    z = torch.randn((len(L),96),device=L.device,generator=gen)
    leverage = triangular(L,z,transpose=True)
    return v.to(G.device),leverage.to(G.device)


def dev_scores(V,mean):
    all_scores,labels = [],[]
    # Half precision uses scale only to protect very small fitted coefficients.
    W = (V*1024).half()
    bias = mean @ (W.float()/1024)
    for rank in range(2):
        data,y = open_cache('dev',rank)
        for _,x,_ in feed(data,y,mean.device,512):
            all_scores.append(torch.mm(x,W,out_dtype=torch.float32)/1024 - bias)
        labels.append(y)
    return torch.cat(all_scores),torch.from_numpy(np.concatenate(labels)).to(mean.device)


def decorrelate(M,prior,t):
    eye = torch.eye(len(M),device=M.device)
    A = torch.linalg.solve(eye-t*M,eye) if t else eye
    norm = (M @ A).diagonal().clamp_min(.0001)/prior
    return A*prior.rsqrt(),norm


def tune(s,y,M,prior):
    options = []
    for t in [0.,.75,1.]:
        A,norm = decorrelate(M,prior,t)
        linear = s @ A
        for gamma in [0.,.4,.75]:
            scale = norm.pow(-gamma)
            for offset in [0.,.15,.35,.5]:
                scores = (linear - offset*norm)*scale
                good = int((scores.argmax(1)==y).sum())
                options.append((good,t,gamma,offset))
    return max(options,key=lambda x:x[0])


def save_solution(file,V,mean,M,prior,lev,counts,config):
    np.savez(file,V=V.cpu().numpy(),mean=mean.cpu().numpy(),M=M.cpu().numpy(),
             prior=prior.cpu().numpy(),leverage=lev.cpu().numpy(),counts=counts,
             config=np.array(json.dumps(config)))


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--full',action='store_true')
    p.add_argument('--layout')
    p.add_argument('--reduction')
    p.add_argument('--blockstats')
    p.add_argument('--fixed')
    p.add_argument('--regs',type=float,nargs='+',default=[.15,1.,5.,20.])
    p.add_argument('--exponent',type=float,default=.6)
    p.add_argument('--out',default='ridge_work.npz')
    a = p.parse_args()
    torch.set_num_threads(1)
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    torch.set_float32_matmul_precision('high')
    torch.manual_seed(0)
    training_store.configure(a.layout,a.reduction)
    fixed = json.loads(Path(a.fixed).read_text()) if a.fixed else None
    assert not a.full or fixed is not None
    parts = ['fit','dev','extra'] if a.full else ['fit']
    G,B,mean,prior,counts = statistics(parts)
    if a.blockstats:
        training_store.save_diagonal_blocks(G,a.blockstats,open_cache(parts[0],0)[0].dims)
    best = -1
    for reg in ([fixed['reg']] if fixed else a.regs):
        exp = fixed['exponent'] if fixed else a.exponent
        V,lev = solve(G,B,reg,exp)
        M = B.T @ V
        M = .5*(M+M.T)
        if fixed:
            cfg = fixed
            good = 0
        else:
            s,y = dev_scores(V,mean)
            good,t,gamma,offset = tune(s,y,M,prior)
            cfg = dict(reg=reg,exponent=exp,t=t,gamma=gamma,offset=offset)
            print('dev linear',good,len(y),cfg,flush=True)
        if good>best:
            best = good
            save_solution(a.out,V,mean,M,prior,lev,counts,cfg)
    if fixed is None:
        print('selected',best,flush=True)


if __name__=='__main__':
    with torch.inference_mode():
        main()
