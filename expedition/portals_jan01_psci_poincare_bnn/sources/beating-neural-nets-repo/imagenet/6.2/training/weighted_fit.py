"""Asymmetric ridge regression with exact per-class Woodbury updates.

The pooled feature covariance supplies a common Cholesky factor. Additional
positive and hard-negative sample weights enter each class's normal equation
as a low-rank update. No gradient steps are used.
"""
import argparse
import json
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import numpy as np
import torch
import training_store
from ridge import statistics,factor,triangular,open_cache,feed,decorrelate


def copy_factor(src,dst):
    for j in range(0,len(src),768):
        dst[j:j+768].copy_(src[j:j+768].cpu())
    torch.cuda.synchronize(dst.device)


def whiten(rank,parts,L,mean,Bwhite,prior,scaling,offset,total):
    device=L.device
    torch.cuda.set_device(device)
    stores=[open_cache(p,rank) for p in parts]
    y=np.concatenate([v for _,v in stores])
    n=len(y)
    d=len(L)
    host_archive=L.numel()*4+n*d>150*(1024**3)
    archived=np.empty((n,d),dtype=np.uint8) if host_archive else torch.empty((n,d),device=device,dtype=torch.uint8)
    hard=torch.empty((n,len(prior)),device=device,dtype=torch.float16)
    leverage=torch.empty(n,device=device)
    mean=mean.to(device)
    bw=Bwhite.to(device)
    prior=prior.to(device)
    A=scaling.to(device)
    offset=offset.to(device)
    pos=0
    t=time.monotonic()
    for data,labels in stores:
        for _,x,target in feed(data,labels,device,1536):
            u=triangular(L,(x.float()-mean).T).T.contiguous()
            h=((u.square().sum(1)+1)/total).clamp(0,.7)
            quant=u.to(torch.float8_e4m3fn).view(torch.uint8)
            archived[pos:pos+len(x)]=quant.cpu().numpy() if host_archive else quant
            # Out-of-sample estimates prevent the row's true label from dominating
            # the difficulty measure for its competing classes.
            s=u@bw
            s+=h[:,None]*prior.sqrt()
            s[torch.arange(len(x),device=device),target]-=h*prior[target].rsqrt()
            s=(s/(1-h[:,None]))@A+offset
            s-=s.mean(1,keepdim=True)
            s/=s.square().mean(1,keepdim=True).clamp_min(1.e-7).sqrt()
            s-=.45*s.amax(1,keepdim=True)
            s.scatter_(1,target[:,None],-10000.)
            hard[pos:pos+len(x)]=s.half()
            leverage[pos:pos+len(x)]=h
            pos+=len(x)
            if pos//150000!=(pos-len(x))//150000:
                print('whiten',rank,pos,round(time.monotonic()-t,1))
    return archived,y,hard,leverage


def gather(rows,archives,device):
    cut=len(archives[0])
    n=len(rows)
    u=torch.empty((n,archives[0].shape[1]),dtype=torch.float16,device=device)
    for j,sel in enumerate([np.flatnonzero(rows<cut),np.flatnonzero(rows>=cut)]):
        if len(sel):
            ix=rows[sel]-(cut if j else 0)
            ar=archives[j]
            if isinstance(ar,np.ndarray):
                v=torch.from_numpy(ar[ix]).to(device).view(torch.float8_e4m3fn).half()
            else:
                v=ar[torch.from_numpy(ix).to(ar.device)].view(torch.float8_e4m3fn).half()
            u[torch.from_numpy(sel).to(device)]=v.to(device)
    return u


def fit_columns(rank,archives,y,hard,base,prior,settings,need_hat):
    device=torch.device('cuda',rank)
    torch.cuda.set_device(device)
    n=len(y)
    d=base.shape[0]
    base=base.to(device)*prior.to(device).sqrt()
    start=500*rank
    out=[torch.empty((d,500),device=device) for _ in settings]
    intercept=[torch.empty(500,device=device) for _ in settings]
    poshat=[np.zeros(n,dtype='f4') for _ in settings] if need_hat else None
    neghat=[np.empty((500,hard.shape[1]),dtype='f2') for _ in settings] if need_hat else None
    t=time.monotonic()
    for j in range(500):
        c=start+j
        pos=np.flatnonzero(y==c)
        neg=hard[c]
        rows=np.r_[pos,neg]
        u=gather(rows,archives,device)
        K=(torch.mm(u,u.T,out_dtype=torch.float32)+1)/n
        w=base[:,c]
        p=float(len(pos)/n)
        res=-(u.float()@w+p)
        res[:len(pos)]+=1
        for k,(pw,nw,negative_target) in enumerate(settings):
            tsize=len(rows) if nw else len(pos)
            inv=torch.full((tsize,),1./pw,device=device)
            if nw: inv[len(pos):]=1./nw
            A=K[:tsize,:tsize].clone()
            A.diagonal().add_(inv)
            L=torch.linalg.cholesky(A)
            rhs=res[:tsize].clone()
            if nw and negative_target:
                rhs[len(pos):]+=negative_target
            a=torch.cholesky_solve(rhs[:,None],L).view(-1)/n
            out[k][:,j]=w+u[:tsize].float().T@a
            intercept[k][j]=p+a.sum()
            if need_hat:
                diag=torch.cholesky_inverse(L).diagonal()
                h=((1+inv.reciprocal())*(inv-inv.square()*diag)).clamp(0,.995)
                poshat[k][pos]=h[:len(pos)].cpu().numpy()
                if nw: neghat[k][j]=h[len(pos):].half().cpu().numpy()
                else: neghat[k][j].fill(0)
        if (j+1)%100==0:
            print('class solves',rank,j+1,round(time.monotonic()-t,1))
    return out,intercept,poshat,neghat


def refined_negatives(archives,y,h,original,bw,prior):
    # Keep the strongest negatives from the pooled discriminant and add new
    # competitors from an independently solved asymmetric regression.
    kept=original[:,:original.shape[1]//2]
    pw,nw,nt=12.,2.,-.12
    with ThreadPoolExecutor(2) as pool:
        fs=[pool.submit(fit_columns,j,archives,y,kept,bw,prior,[(pw,nw,nt)],False) for j in range(2)]
        res=[f.result() for f in fs]
    device=bw.device
    W=torch.cat([r[0][0].to(device) for r in res],1)
    b=torch.cat([r[1][0].to(device) for r in res])
    sd=W.square().sum(0).clamp_min(1.e-10).sqrt()
    sep=(bw*W).sum(0)*prior.rsqrt()
    W=(1024*W).half()
    scored=[]
    pos=0
    for archive in archives:
        out=torch.empty((len(archive),1000),device=device,dtype=torch.float16)
        for lo in range(0,len(archive),1024):
            batch=archive[lo:lo+1024]
            if isinstance(batch,np.ndarray): batch=torch.from_numpy(batch)
            u=batch.to(device).view(torch.float8_e4m3fn).half()
            n=len(u)
            lab=torch.from_numpy(y[pos:pos+n]).to(device)
            lev=torch.from_numpy(h[pos:pos+n]).to(device)
            high=(1+pw)*lev/(1.+pw*lev)
            pred=torch.mm(u,W,out_dtype=torch.float32)/1024.+b
            ar=torch.arange(n,device=device)
            true=(pred[ar,lab]-high)/(1.-high).clamp_min(.02)
            pred/=1.-lev[:,None]
            pred[ar,lab]=true
            pred=(pred-.2*sep)/sd
            pred-=pred.mean(1,keepdim=True)
            pred*=pred.square().mean(1,keepdim=True).clamp_min(1.e-8).rsqrt()
            pred-=.45*pred.amax(1,keepdim=True)
            pred.scatter_(1,lab[:,None],-10000.)
            out[lo:lo+n]=pred.half()
            pos+=n
        scored.append(out)
    score=torch.cat(scored).T.contiguous()
    score.scatter_(1,torch.from_numpy(kept.copy()).to(device),-10000.)
    additional=score.topk(original.shape[1]-kept.shape[1],dim=1).indices.cpu().numpy()
    print('refined hard negatives',kept.shape[1],additional.shape[1])
    return np.concatenate([kept,additional],1)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--layout',default='layout_base.json')
    p.add_argument('--reduction')
    p.add_argument('--solution',default='baseline_solution.npz')
    p.add_argument('--base-policy')
    p.add_argument('--family',choices=['broad','near','margin','boundary','hinge'],default='broad')
    p.add_argument('--out',default='weighted_solution.npz')
    p.add_argument('--neg',type=int,default=1152)
    p.add_argument('--fixed')
    p.add_argument('--no-hat',action='store_true')
    p.add_argument('--emit-hat',action='store_true')
    p.add_argument('--refine-hard',action='store_true')
    p.add_argument('--active-passes',type=int,default=0)
    p.add_argument('--full',action='store_true')
    a=p.parse_args()
    training_store.configure(a.layout,a.reduction)
    torch.manual_seed(0)
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    policy=json.loads(Path(a.fixed).read_text()) if a.fixed else None
    assert not a.full or policy
    if a.base_policy:
        cfg=json.loads(Path(a.base_policy).read_text())
    else:
        with np.load(a.solution) as z:
            cfg=json.loads(str(z['config']))
    parts=['fit','dev','extra'] if a.full else ['fit']
    G,B,mean,prior,counts=statistics(parts)
    if cfg.get('augmentation'):
        from augmentation import apply
        apply(G,cfg)
    total=int(counts.sum())
    L=factor(G,cfg['reg'],cfg['exponent'])
    copy_factor(L,G)
    bw=triangular(G,B)
    M=bw.T@bw
    M=(M+M.T)*.5
    A,norm=decorrelate(M,prior,cfg['t'])
    scale=norm.pow(-cfg['gamma'])
    scaleA=A*scale
    offset=-cfg['offset']*norm*scale
    with ThreadPoolExecutor(2) as pool:
        fs=[pool.submit(whiten,j,parts,fac,mean,bw,prior,scaleA,offset,total) for j,fac in enumerate([G,L])]
        chunks=[f.result() for f in fs]
    archives=[c[0] for c in chunks]
    y=np.concatenate([c[1] for c in chunks])
    h=np.concatenate([c[3].cpu().numpy() for c in chunks])
    difficulty=torch.cat([c[2].to('cuda:0') for c in chunks]).T.contiguous()
    neg=policy['neg'] if policy else a.neg
    hard=difficulty.topk(neg,dim=1).indices.cpu().numpy()
    del difficulty,chunks,fs
    torch.cuda.empty_cache()
    refine=policy.get('refine_hard',False) if policy else a.refine_hard
    if refine: hard=refined_negatives(archives,y,h,hard,bw,prior)
    settings=[(policy['positive'],policy['negative'],policy.get('negative_target',0.))] if policy else [(5,0,0),(25,0,0),(100,0,0),(25,8,0),(80,20,0),(200,50,0)]
    if not policy and a.family=='near':
        settings=[(12,3,0),(20,3,0),(25,5,0),(35,6,0),(50,4,0),(50,10,0)]
    if not policy and a.family=='margin':
        settings=[(4,1,0),(8,2,0),(12,3,0),(6,1,-.08),(8,1.5,-.18),(16,2,-.20)]
    if not policy and a.family=='boundary':
        settings=[(16,2,-.2),(24,3,-.25),(36,3,-.32),(55,4,-.4),(30,1.5,-.48),(55,2,-.65)]
    if not policy and a.family=='hinge':
        settings=[(20,3,-.2),(32,4,-.32),(28,2,-.4)]
    passes=policy.get('active_passes',0) if policy else a.active_passes
    worker=fit_columns
    if passes:
        from active_weighting import fit_columns as worker
    write_hat=not a.no_hat and (bool(policy) or a.emit_hat)
    with ThreadPoolExecutor(2) as pool:
        fs=[pool.submit(worker,j,archives,y,hard,bw,prior,settings,write_hat,*([passes] if passes else [])) for j in range(2)]
        fits=[f.result() for f in fs]
    del archives
    if not policy:
        dev,lab=[],[]
        for rank in range(2):
            data,yv=open_cache('dev',rank)
            for _,x,_ in feed(data,yv,G.device,1024):
                dev.append(triangular(G,(x.float()-mean).T).T.half())
            lab.append(yv)
        dev=torch.cat(dev)
        target=torch.from_numpy(np.concatenate(lab)).cuda()
    best=-1
    for j,(pw,nw,negative_target) in enumerate(settings):
        W=torch.cat([f[0][j].to(G.device) for f in fits],1)
        b=torch.cat([f[1][j].to(G.device) for f in fits])
        sd=W.square().sum(0).clamp_min(1.e-12).sqrt()
        sep=(bw*W).sum(0)*prior.rsqrt()
        if policy:
            picked=policy
            good=0
        else:
            linear=torch.mm(dev,W.half(),out_dtype=torch.float32)
            options=[]
            for e in [0.,.5,1.]:
                sc=sd.pow(-e)
                for bi in [0.,1.]:
                    for penalty in [0.,.2,.45]:
                        pred=(linear+bi*b-penalty*sep)*sc
                        options.append((int((pred.argmax(1)==target).sum()),e,bi,penalty))
            good,e,bi,pe=max(options,key=lambda v:v[0])
            picked=dict(positive=pw,negative=nw,negative_target=negative_target,neg=neg,exponent=e,bias=bi,penalty=pe)
            if refine: picked['refine_hard']=True
            if passes: picked['active_passes']=passes
            print('asymmetric ridge dev',good,picked,flush=True)
        if good>best:
            best=good
            bestj=j
            bestW,bestb,bestsd,bestsep,bestcfg=W,b,sd,sep,picked
    W=triangular(G,bestW,transpose=True)*prior.rsqrt()
    read=prior.sqrt()*bestsd.pow(-bestcfg['exponent'])
    intercept=(bestcfg['bias']*bestb-bestcfg['penalty']*bestsep)*bestsd.pow(-bestcfg['exponent'])
    payload=dict(V=W.cpu().numpy(),mean=mean.cpu().numpy(),prior=prior.cpu().numpy(),
                 M=M.cpu().numpy(),counts=counts,config=json.dumps(cfg),weighted=json.dumps(bestcfg),
                 base_scale=read.cpu().numpy(),base_bias=intercept.cpu().numpy(),reg_bias=bestb.cpu().numpy())
    if write_hat:
        # Reorder the rank-major temporary layout to the public partition-major layout.
        perm=[]
        part_offset=0
        pieces=[[],[]]
        for part in parts:
            ns=[len(open_cache(part,j)[0]) for j in range(2)]
            for j in range(2):
                pieces[j].append(np.arange(part_offset,part_offset+ns[j]))
                part_offset+=ns[j]
        loc=np.concatenate([*pieces[0],*pieces[1]])
        to_rank=np.argsort(loc)
        payload.update(ordinary_hat=h[to_rank],positive_hat=(fits[0][2][bestj]+fits[1][2][bestj])[to_rank],
                       hard_rows=loc[hard].astype(np.int32),hard_hat=np.concatenate([f[3][bestj] for f in fits]))
        if passes: payload['hard_active']=np.concatenate([f[4][bestj] for f in fits])
    np.savez(a.out,**payload)
    if not policy:
        Path('weighted_config.json').write_text(json.dumps(bestcfg,indent=2)+'\n')


if __name__=='__main__':
    with torch.inference_mode(): main()
