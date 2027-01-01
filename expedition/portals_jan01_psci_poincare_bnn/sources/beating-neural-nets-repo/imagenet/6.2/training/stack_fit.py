"""Fit a compact joint crop classifier on photos excluded from an auxiliary primary fit."""
import argparse
from functools import partial
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import numpy as np
from dataio import index,balanced
from extract import subset
from fusion_cache import decode,stack
from image_batches import batches


def rows_and_counts(full,n):
    parts=['fit','dev','extra'] if full else ['fit']
    ys=index()['y']
    hold=[]
    ct=np.zeros(1000,dtype='i8')
    for j,part in enumerate(parts):
        for rank,rows in enumerate(np.array_split(subset(part),2)):
            rng=np.random.default_rng(np.random.SeedSequence([0,rank,j,731]))
            mask=rng.random(len(rows))<.24
            hold.append(rows[mask])
            ct+=np.bincount(ys[rows[~mask]],minlength=1000)
    selected=np.random.default_rng(0).choice(np.concatenate(hold),n,replace=False)
    return np.sort(selected),ct


def worker(a):
    import torch
    from choice.fusion_features import FusionEncoder
    from choice.fast_fisher import install
    from choice.channels import ChannelMap
    from choice.view_scores import vectors
    from choice.weighting import Projection,expand_weights
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    cfg=json.loads(Path(a.policy).read_text())
    path=Path(a.dir)
    rows,ct=rows_and_counts(a.full,a.n)
    enc=FusionEncoder('choice',cfg)
    install(enc)
    for name,indexes in ([('held',rows)] if a.full else [('held',rows),('dev',balanced('dev',16))]):
        ranks=cfg['ranks']
        if a.basis_layout and name=='held':
            other=json.loads(Path(a.basis_layout).read_text())
            assert other['streams']==cfg['streams']
            ranks=other['ranks']
        chan=ChannelMap(path/'channel_axes.npz',cfg['streams'],ranks,'cuda')
        if name=='held':
            with np.load(a.basis) as z:
                assert np.array_equal(z['counts'],ct)
                W=(torch.from_numpy(z['V']).cuda()*1024).half()
                bias=-(torch.from_numpy(z['mean']).cuda()@W.float())
        else:
            w=Projection(path/'projection.npz','cuda')
            W=expand_weights(w)
            bias=w.bias
        ids=np.array_split(indexes,2)[a.rank]
        result=np.empty((len(ids),3,1000),'f2')
        for _,rs,pics in batches(ids,16,24,partial(decode,recipe=cfg),stack):
            xs=vectors(enc,[torch.from_numpy(pic).cuda() for pic in pics],chan,[True]*3,joint=True)
            val=(torch.mm(xs,W,out_dtype=torch.float32)+bias)/1024.
            val=val.view(3,len(rs),1000).transpose(0,1)
            at=np.searchsorted(ids,rs)
            assert np.array_equal(ids[at],rs)
            result[at]=val.half().cpu().numpy()
        np.save(Path(a.temp)/f'{name}{a.rank}.npy',result)
        print('cross-fitted crop responses',name,a.rank,len(result),flush=True)


def pack(W,G,mean,bias,rank,k):
    import torch
    # Factorize the residual after preserving own-class and sparse rival effects.
    scale=G.diagonal().clamp_min(.0001).sqrt().half()
    v=(W*scale[:,None]).contiguous()
    d,c=v.shape
    block=v.reshape(-1,c,c)
    diag=block.diagonal(dim1=1,dim2=2).clone().half()
    block.diagonal(dim1=1,dim2=2).zero_()
    ix=v.abs().topk(k,dim=0).indices
    large=v.gather(0,ix)
    v.scatter_(0,ix,0.)
    def quant(x):
        sc=(x.abs().amax(0)/127).clamp_min(1.e-7).half()
        return (x/sc).round().clamp(-127,127).to(torch.int8),sc
    q,vs=quant(large)
    gen=torch.Generator(device=v.device).manual_seed(0)
    omega=torch.randn((c,rank+24),generator=gen,device=v.device)
    u=torch.linalg.qr(v@omega,mode='reduced')[0]
    for _ in range(2):
        u=torch.linalg.qr(v@(v.T@u),mode='reduced')[0]
    l,s,r=torch.linalg.svd(u.T@v,full_matrices=False)
    A,ls=quant((u@l[:,:rank])*s[:rank].sqrt())
    B,rs=quant(r[:rank]*s[:rank,None].sqrt())
    return dict(left=A,lscale=ls,right=B,rscale=rs,center=mean.half(),scale=scale,
                diagonal=diag,indices=ix.T.short().contiguous(),values=q.T.contiguous(),
                vscale=vs,bias=bias)


def train(a):
    import torch
    from choice.stacking import Stacking,design
    from choice.kernel_map import standard
    from calibrate import stats
    from ridge import decorrelate
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    def get(name):
        return torch.from_numpy(np.concatenate([np.load(Path(a.temp)/f'{name}{j}.npy') for j in range(2)])).cuda()
    held=get('held')
    mu=held[:,0].mean(0,dtype=torch.float32)
    sd=held[:,0].float().std(0).clamp_min(.001)
    X=torch.cat([design(x,mu,sd) for x in held.split(4096)])
    rows,_=rows_and_counts(a.full,a.n)
    y=torch.from_numpy(index()['y'][rows].astype('i8')).cuda()
    G,B,center,prior=stats(X,y)
    del X,held
    fixed=json.loads(Path(a.fixed).read_text()) if a.fixed else None
    if not fixed:
        z=get('dev')
        with np.load(Path(a.dir)/'kernel.npz') as p:
            q=[torch.from_numpy(p[k]).cuda() for k in ('mean','sd')]
        xd=design(z,*q)
        devrows=balanced('dev',16)
        labels=torch.from_numpy(index()['y'][devrows].astype('i8')).cuda()
        views=torch.from_numpy(np.concatenate([np.load(a.views+str(j)+'.npz')['p'] for j in range(2)])).cuda().float()
        base=standard(.3*views[:,0]+.3*views[:,1]+.4*views[:,2])
    best=-1
    model=Path(a.dir)/'stack.npz'
    for reg in ([fixed['reg']] if fixed else [.003,.03,.2]):
        A=G.clone()
        A.diagonal().add_(reg*G.diagonal().clamp_min(.0001)+.00015)
        for jitter in [0.,.0005,.004,.03]:
            if jitter: A.diagonal().add_(jitter)
            L,info=torch.linalg.cholesky_ex(A)
            if int(info)==0: break
        assert int(info)==0
        W=torch.cholesky_solve(B,L)
        M=B.T@W
        for t in ([fixed['t']] if fixed else [0.,1.]):
            S,norm=decorrelate(.5*(M+M.T),prior,t)
            exp=fixed['exponent'] if fixed else .45
            V=(W@S)*norm.pow(-exp)
            beta=fixed['offset'] if fixed else .22
            b=-beta*norm.pow(1-exp)
            rank=fixed['rank'] if fixed else 60
            k=fixed['sparse'] if fixed else 96
            data=pack(V,G,center,b,rank,k)
            temp=Path(a.temp)/'current.npz'
            np.savez(temp,**{key:v.cpu().numpy() for key,v in data.items()})
            if not fixed:
                head=Stacking(temp,'cuda')
                pred=standard(torch.cat([head.apply(x) for x in xd.split(256)]))
                options=[(int((((1-w)*base+w*pred).argmax(1)==labels).sum()),w) for w in [.08,.18,.3,.45,.60,.8]]
                score,blend=max(options)
            else: score,blend=0,fixed['blend']
            if score>best:
                best=score
                cfg=dict(n=a.n,reg=reg,t=t,exponent=exp,offset=beta,rank=rank,sparse=k,blend=blend)
                model.write_bytes(temp.read_bytes())
                if not fixed:
                    np.savez(a.prefix+'_stack_dev.npz',p=pred.half().cpu().numpy(),row=devrows)
                    Path(a.prefix+'_stack.json').write_text(json.dumps(cfg,indent=2)+'\n')
            print('joint view fit',score,reg,t,blend,flush=True)


def main():
    p=argparse.ArgumentParser()
    for name in ['dir','policy','basis']: p.add_argument('--'+name,required=True)
    p.add_argument('--views')
    p.add_argument('--basis-layout')
    p.add_argument('--prefix',default='current')
    p.add_argument('--fixed')
    p.add_argument('--full',action='store_true')
    p.add_argument('--n',type=int,default=196608)
    p.add_argument('--temp')
    p.add_argument('--rank',type=int,default=-1)
    a=p.parse_args()
    if a.fixed: a.n=json.loads(Path(a.fixed).read_text())['n']
    assert not a.full or a.fixed
    import torch
    with torch.inference_mode():
        if a.rank>=0:
            worker(a)
            return
        with tempfile.TemporaryDirectory() as tmp:
            a.temp=tmp
            cards=os.environ['CUDA_VISIBLE_DEVICES'].split(',')
            ps=[subprocess.Popen([sys.executable,'-B',__file__,*sys.argv[1:],'--temp',tmp,'--rank',str(j)],
                env=dict(os.environ,CUDA_VISIBLE_DEVICES=c)) for j,c in enumerate(cards)]
            assert not any([v.wait() for v in ps])
            train(a)


if __name__=='__main__': main()
