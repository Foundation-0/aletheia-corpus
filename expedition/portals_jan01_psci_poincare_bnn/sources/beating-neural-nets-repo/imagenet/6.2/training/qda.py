"""Estimate and validate regularized Gaussian class densities in score space."""
import argparse
import json
import time
from pathlib import Path

import numpy as np
import torch
from choice.decision import Decision,block_term,standardized,transform
from ridge import decorrelate


def class_mean(x,edges,square=False):
    out = []
    for begin,end in zip(edges[:-1],edges[1:]):
        v = x[begin:end].float()
        out.append((v.square() if square else v).mean(0))
    return torch.stack(out)


def coordinates(s,edges,warp,shrink):
    scale = (s.float().std(0)*warp).clamp_min(1.e-4) if warp else s.new_ones(s.shape[1]).float()
    x = ((s.float()/scale).asinh() if warp else s.float())
    center = x.mean(0)
    x = (x-center).half()
    m = class_mean(x,edges)
    frac = torch.from_numpy(np.diff(edges)/len(s)).to(m)
    C = torch.mm(x.T,x,out_dtype=torch.float32)/len(x) - m.T@(frac[:,None]*m)
    sd = C.diagonal().clamp_min(.00001).rsqrt()
    corr = C * sd[:,None] * sd
    lam,U = torch.linalg.eigh(corr.double())
    T = (sd[:,None]*((U*((1-shrink)*lam.clamp_min(0)+shrink).rsqrt())@U.T).float()).half()
    z = x @ T
    mean = class_mean(z,edges)
    var = (class_mean(z,edges,True)-mean.square()).clamp_min(.025)
    return z,mean,var,dict(T=T,center=center,scale=scale)


def subcov(z,mean,var,edges,m):
    idx = (var + .2*mean.square()).topk(m,dim=1).indices
    S = []
    for c,(lo,hi) in enumerate(zip(edges[:-1],edges[1:])):
        dx = (z[lo:hi,idx[c]].float()-mean[c,idx[c]]).half()
        S.append(torch.mm(dx.T,dx,out_dtype=torch.float32)/max(len(dx)-1,1))
    return idx,torch.stack(S)


def block_params(idx,C,mean,d,rho):
    scale = d.gather(1,idx).rsqrt()
    corr = C * scale[:,:,None] * scale[:,None,:]
    lam,U = torch.linalg.eigh(corr)
    lam = 1 + rho*(lam.clamp_min(.0001)-1)
    K = (U*((lam.reciprocal()-1)[:,None,:])) @ U.transpose(1,2)
    K = K * scale[:,:,None] * scale[:,None,:]
    return K.half(),mean.gather(1,idx).half(),lam.log().sum(1)


def as_numpy(t):
    return {k:v.detach().cpu().numpy() if torch.is_tensor(v) else v for k,v in t.items()}


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--dir',default='choice')
    p.add_argument('--solution',default='ridge_work.npz')
    p.add_argument('--fixed')
    p.add_argument('--scratch',default='.')
    p.add_argument('--m',type=int,default=64)
    a = p.parse_args()
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    fixed = json.loads(Path(a.fixed).read_text()) if a.fixed else None
    with np.load(a.solution) as ps:
        M,prior = [torch.from_numpy(ps[k]).cuda() for k in ['M','prior']]
        cfg = json.loads(str(ps['config']))
    baseA,norm = decorrelate(M,prior,cfg['t'])
    baseA = (baseA*norm.pow(-cfg['gamma'])).half()
    baseb = -cfg['offset']*norm.pow(1-cfg['gamma'])
    s = torch.from_numpy(np.load(Path(a.scratch)/'fit_scores.npy')).cuda()
    y = np.load(Path(a.scratch)/'fit_score_labels.npy').astype(int)
    edges = np.r_[0,np.cumsum(np.bincount(y,minlength=1000))]
    s = s[torch.from_numpy(np.argsort(y,kind='stable')).cuda()]
    if not fixed:
        with np.load(Path(a.scratch)/'eval_scores.npz') as ev:
            sv = torch.from_numpy(ev['s']).cuda()
            yv = torch.from_numpy(ev['y']).cuda()
        linear = standardized((sv.half() @ baseA).float()+baseb)
        print('packed linear',int((linear.argmax(1)==yv).sum()),len(yv))
    best = -1
    dest = Path(a.dir)
    m = fixed['m'] if fixed else a.m
    t = time.monotonic()
    for warp in ([fixed['warp']] if fixed else [0.,3.,1.25]):
        shrink = fixed['shrink'] if fixed else .07
        z,mean,var,params = coordinates(s,edges,warp,shrink)
        idx,C = subcov(z,mean,var,edges,m)
        if not fixed:
            zv = transform(sv,params['scale'],params['center'],params['T'],warp)
        for alpha in ([fixed['alpha']] if fixed else [.0,.35,.75,1.]):
            d = (1-alpha)+alpha*var
            A = (mean/d).T.contiguous().half()
            B = (-.5*(d.reciprocal()-1)).T.contiguous().half()
            center_dist = (mean.square()/d).sum(1)
            logdet = d.log().sum(1)
            if not fixed:
                pre = (zv.half() @ A).float() + (zv.square().half() @ B).float()
            for rho in ([fixed['rho']] if fixed else [0.,.55,.9]):
                if rho:
                    K,cm,logsub = block_params(idx,C,mean,d,rho)
                    if not fixed:
                        block = torch.cat([block_term(x,idx,cm,K) for x in zv.split(256)])
                else:
                    K,cm = mean.new_empty((0,),dtype=torch.float16),mean.new_empty((0,),dtype=torch.float16)
                    logsub,block = 0.,0.
                for penalty in ([fixed['penalty']] if fixed else [.72,1.,1.2]):
                    bias = -.5*(center_dist + penalty*(logdet+logsub))
                    if not fixed:
                        gauss = standardized(pre+block+bias)
                    for blend in ([fixed['blend']] if fixed else [0.,.25,.5,.75]):
                        if fixed:
                            correct = 0
                        else:
                            pred = ((1-blend)*gauss+blend*linear).argmax(1)
                            correct = int((pred==yv).sum())
                        if correct>best:
                            best = correct
                            config = dict(warp=warp,shrink=shrink,m=m,alpha=alpha,rho=rho,
                                          penalty=penalty,blend=blend)
                            payload = dict(**params,A=A,B=B,bias=bias,K=K,cm=cm,
                                           idx=idx.short() if rho else idx.new_empty(0,dtype=torch.int16),
                                           warp=warp,blend=blend,baseA=baseA,baseb=baseb)
                            best_cfg,best_data = config,as_numpy(payload)
        print('Gaussian',warp,'best',best,best_cfg,round(time.monotonic()-t,2))
    np.savez(dest/'decision.npz',**best_data)
    if not fixed:
        Path('decision_config.json').write_text(json.dumps(best_cfg,indent=2)+'\n')
        classifier = Decision(dest/'decision.npz','cuda')
        score = torch.cat([classifier(x) for x in sv.split(256)])
        print('stored validation',int((score.argmax(1)==yv).sum()))


if __name__=='__main__':
    with torch.inference_mode():
        main()
