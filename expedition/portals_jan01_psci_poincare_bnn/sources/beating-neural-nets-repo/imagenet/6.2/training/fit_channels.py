"""Estimate shared within-word class information from all training labels."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import time
import numpy as np
import torch
import training_store
from choice.channels import WIDTHS,word_tensor


def stats(rank,parts,names):
    torch.cuda.set_device(rank)
    device=torch.device('cuda',rank)
    dims=[WIDTHS[n][0]*sum(WIDTHS[n][1]) for n in names]
    means=torch.zeros((1000,sum(dims)),device=device)
    covs={n:torch.zeros((sum(WIDTHS[n][1]),)*2,device=device) for n in names}
    counts=np.zeros(1000,dtype=np.int64)
    sampled=0
    for part in parts:
        store=training_store.PackedRows(part,rank)
        counts+=np.bincount(store.labels,minlength=1000)
        for lo in range(0,len(store),2048):
            x=store.tensor(lo,min(lo+2048,len(store)),device)
            y=torch.from_numpy(store.labels[lo:lo+len(x)]).to(device)
            hot=x.new_zeros((len(x),1000))
            hot.scatter_(1,y[:,None],1)
            means+=torch.mm(hot.T,x,out_dtype=torch.float32)
            # The moment sample is chosen by a reproducible generator independent
            # of the labels. Every training row enters the class means.
            gen=np.random.default_rng(np.random.SeedSequence([0,rank,lo,['fit','dev','extra'].index(part)]))
            ix=torch.from_numpy(gen.choice(len(x),size=max(1,len(x)//12),replace=False)).to(device)
            sampled+=len(ix)
            for name,v in zip(names,x[ix].split(dims,1)):
                w=word_tensor(v,name).flatten(0,1)
                covs[name]+=torch.mm(w.T,w,out_dtype=torch.float32)
    return means.cpu().numpy(),{k:c.cpu().numpy() for k,c in covs.items()},counts,sampled


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--layout',required=True)
    p.add_argument('--out',required=True)
    p.add_argument('--full',action='store_true')
    a=p.parse_args()
    training_store.configure(a.layout)
    assert 'ranks' not in training_store.settings
    names=training_store.settings['streams']
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    parts=['fit','dev','extra'] if a.full else ['fit']
    t=time.monotonic()
    with ThreadPoolExecutor(2) as pool:
        fs=[pool.submit(stats,j,parts,names) for j in range(2)]
        (s1,c1,n1,m1),(s2,c2,n2,m2)=[f.result() for f in fs]
    counts=n1+n2
    n=counts.sum()
    sums=torch.from_numpy(s1+s2).cuda()
    prior=torch.from_numpy(counts/n).cuda()
    dims=[WIDTHS[k][0]*sum(WIDTHS[k][1]) for k in names]
    arrays={}
    for name,v in zip(names,sums.split(dims,1)):
        words=WIDTHS[name][0]
        means=word_tensor(v,name).double()/torch.from_numpy(counts).cuda()[:,None,None]
        u=(means*prior[:,None,None]).sum(0)
        b=((means-u)*prior.sqrt()[:,None,None]).flatten(0,1)
        B=b.T@b/words
        C=torch.from_numpy(c1[name]+c2[name]).cuda().double()/((m1+m2)*words)-u.T@u/words
        C.diagonal().add_(.05*C.diagonal().clamp_min(.02)+.0001)
        L=torch.linalg.cholesky(C)
        A=torch.linalg.solve_triangular(L,B,upper=False)
        A=torch.linalg.solve_triangular(L,A.T,upper=False)
        e,U=torch.linalg.eigh(.5*(A+A.T))
        P=torch.linalg.solve_triangular(L.T,U.flip(1),upper=True)
        P=P/P.norm(dim=0).clamp_min(1.e-9)
        arrays[name]=P.half().cpu().numpy()
        e=e.flip(0).clamp_min(0)
        print('channels',name,[round(float(e[:r].sum()/e.sum()),3) for r in [48,64,96,128,160]])
    np.savez(a.out,**arrays)
    print('estimated axes from',n,'images',round(time.monotonic()-t,2))


if __name__=='__main__':
    with torch.inference_mode(): main()
