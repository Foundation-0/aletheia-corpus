"""PCA and mirror-tied diagonal Gaussian mixtures, fitted only to sampled fit patches."""
import argparse
import json
import time
from pathlib import Path

import numpy as np
import torch
from choice.local_features import descriptors, mirror_perms, pyramid_sizes


def sample():
    gen = torch.Generator(device='cuda').manual_seed(0)
    samples = [[], []]
    take = [23,20,17,14,12,9,5]
    for j, file in enumerate(sorted(Path('patch_sample').glob('*.npy'))):
        batch = torch.from_numpy(np.load(file)).cuda()
        sizes = pyramid_sizes(*batch.shape[1:3])
        for level, pair in enumerate(descriptors(batch, sizes)):
            b,n,_ = pair[0].shape
            ix = torch.randint(n, (b,take[level]), device='cuda', generator=gen)
            rows = torch.arange(b,device='cuda')[:,None]
            for data, x in zip(samples, pair):
                data.append(x[rows,ix])
        if j % 64 == 0:
            print('patch sample batch', j, flush=True)
    for stream, parts in zip(('shape','color'),samples):
        np.save(f'patch_{stream}.npy', torch.cat([p.reshape(-1,p.shape[-1]) for p in parts]).cpu().numpy())


def parity_pca(raw, perm, d):
    # Diagonalize reflection in closed form. Then decompose each parity subspace.
    v = torch.randperm(len(raw),device=raw.device)[:min(len(raw),400000)]
    a = raw[v].double()
    mu = a.mean(0)
    mu = (mu + mu[perm]) / 2
    a = a - mu
    cov = a.T @ a / len(a)
    cov = (cov + cov[perm][:,perm]) * .5
    scale = cov.diag().clamp_min(1.e-6).rsqrt()
    cov *= scale[:,None] * scale[None,:]
    n = len(perm)
    axes = []
    for sign in [1,-1]:
        basis = []
        for i,k in enumerate(perm):
            if i < k or (i==k and sign==1):
                vec = np.zeros(n)
                if i == k:
                    vec[i] = 1.
                else:
                    vec[i] = 2**(-.5)
                    vec[k] = sign*2**(-.5)
                basis.append(vec)
        Q = torch.from_numpy(np.stack(basis).T.copy()).to(cov)
        lam, U = torch.linalg.eigh(Q.T @ cov @ Q)
        basis = Q @ U
        for i, value in enumerate(lam.cpu().tolist()):
            axes.append((value,sign,basis[:,i]))
    axes.sort(key=lambda t:t[0], reverse=True)
    axes = axes[:d]
    P = scale[:,None] * torch.stack([vec / max(ev, .02)**.5 for ev,_,vec in axes],1)
    return P.float(), (-mu @ P).float(), torch.tensor([s for _,s,_ in axes],device=a.device).float()


def gmm_constants(mu, var, prior, signs):
    # The two orientations share a diagonal covariance and a mixture mass.
    inv = var.reciprocal()
    a = mu * inv
    c = -.5 * inv
    bias = prior.clamp_min(1.e-12).log() - .5*(mu.square()*inv+var.log()).sum(1)
    return torch.cat([torch.cat([a, a*signs],0), torch.cat([c,c],0)],1).T.contiguous(), bias.repeat(2)


def fit_gmm(x, signs, k, iterations=27):
    x = x.float().clamp(-6,6).contiguous()
    n,d = x.shape
    gen = torch.Generator(device=x.device).manual_seed(0)
    mu = x[torch.randperm(n,generator=gen,device=x.device)[:k]].clone()
    var = torch.ones_like(mu)
    prior = torch.full((k,),1./k,device=x.device)
    for step in range(iterations):
        limit = 160000 if step < 7 else (440000 if step < 15 else n)
        ids = torch.randperm(n,generator=gen,device=x.device)[:limit]
        A, bias = gmm_constants(mu,var,prior,signs)
        stats = torch.zeros((k,2*d+1),device=x.device)
        for idx in ids.split(8192):
            t = x[idx]
            t2 = t.square()
            logits = torch.cat([t,t2],1) @ A + bias
            if step < 3:
                logits *= .75
            p,q = logits.softmax(1).split(k,dim=1)
            mass = p + q
            stats[:,0] += mass.sum(0)
            stats[:,1:d+1] += p.T @ t + (q.T @ t) * signs
            stats[:,d+1:] += mass.T @ t2
        count = stats[:,0].clamp_min(.01)
        mu = stats[:,1:1+d] / count[:,None]
        var = ((stats[:,d+1:] / count[:,None]) - mu.square()).clamp_min(.08)
        if step < 2:
            var = .5 + .5 * var
        tiny = count < max(5., .008*len(ids)/k)
        mu[tiny] = x[torch.randint(n,(int(tiny.sum()),),generator=gen,device=x.device)]
        var[tiny] = 1.
        prior = torch.where(tiny, .2*len(ids)/k, count)
        prior /= prior.sum()
        if step % 5 == 0 or step == iterations-1:
            print('EM',step,'min mass',float(prior.min()), 'mean variance',float(var.mean()))
    return mu,var,prior


def learn(stream, k, d, outfile):
    torch.manual_seed(0)
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    raw = torch.from_numpy(np.load(f'patch_{stream}.npy')).cuda()
    perm = mirror_perms()[0 if stream=='shape' else 1]
    P, bias, signs = parity_pca(raw,perm,d)
    x = (raw @ P.half()).float() + bias
    mu,var,prior = fit_gmm(x,signs,k)
    params = dict(P=P,bias=bias,signs=signs,mu=mu,var=var,prior=prior)
    np.savez(outfile, **{k:v.cpu().numpy() for k,v in params.items()})


if __name__=='__main__':
    p = argparse.ArgumentParser()
    p.add_argument('mode',choices=['sample','shape','color'])
    p.add_argument('k',nargs='?',type=int)
    p.add_argument('d',nargs='?',type=int)
    p.add_argument('outfile',nargs='?')
    a = p.parse_args()
    with torch.inference_mode():
        if a.mode=='sample':
            sample()
        else:
            learn(a.mode,a.k,a.d,a.outfile)
