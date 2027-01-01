"""Fit and validate class-conditional mixtures of discriminant-space exemplars."""
import argparse
import json
import time
from pathlib import Path

import numpy as np
import torch

from choice.kernel_map import KernelDecision,standard
from choice.density import joint_embedding
from choice.weighting import expand_weights


class DenseHead:
    def __init__(self,w):
        self.Q=expand_weights(w)
        self.bias=w.bias
    def __call__(self,x):
        return (torch.mm(x,self.Q,out_dtype=torch.float32)+self.bias)/1024


def visual_axes(h,q):
    mean=h.float().mean(0)
    C=torch.zeros((h.shape[1],h.shape[1]),device=h.device)
    for x in h.split(8192):
        dx=(x.float()-mean).half()
        C+=torch.mm(dx.T,dx,out_dtype=torch.float32)
    C/=len(h)
    ev,U=torch.linalg.eigh(C.double())
    P=(U[:,-q:]*ev[-q:].clamp_min(.001).pow(-.32)).float()
    return mean,P.half()


def centroids(z,edges,k):
    gen=torch.Generator(device='cuda').manual_seed(0)
    means,weights=[],[]
    for lo,hi in zip(edges[:-1],edges[1:]):
        x=z[lo:hi].float()
        c=x[torch.randperm(len(x),generator=gen,device='cuda')[:k]]
        for _ in range(15):
            ix=(x@c.T).argmax(1)
            hot=x.new_zeros((len(x),k))
            hot.scatter_(1,ix[:,None],1)
            mean=hot.T@x
            norm=mean.norm(dim=1,keepdim=True)
            c=torch.where(norm>.0001,mean/norm.clamp_min(.0001),c)
        m=hot.sum(0)+1
        means.append(c)
        weights.append((m/m.sum()).log())
    return torch.cat(means).half(),torch.cat(weights)


def compress(c,d=8):
    n,q=c.shape
    g=q//d
    assert q%d==0
    v=c.view(n,g,d).transpose(0,1).float().contiguous()
    gen=torch.Generator(device=c.device).manual_seed(0)
    tables,indices,dec=[],[],[]
    for lo in range(0,g,4):
        x=v[lo:lo+4]
        t=x[:,torch.randperm(n,generator=gen,device=c.device)[:256]].contiguous()
        for j in range(15):
            logits=2*torch.bmm(x,t.transpose(1,2))-t.square().sum(2)[:,None,:]
            idx=logits.argmax(2)
            sums=torch.zeros_like(t)
            sums.scatter_add_(1,idx[:,:,None].expand(-1,-1,d),x)
            cnt=x.new_zeros((len(x),256))
            cnt.scatter_add_(1,idx,torch.ones_like(idx,dtype=torch.float32))
            if j<14:
                t=torch.where(cnt[:,:,None]>0,sums/cnt[:,:,None].clamp_min(1),t)
        tables.append(t.half())
        indices.append(idx.byte())
        dec.append(torch.gather(t.half(),1,idx[:,:,None].expand(-1,-1,d)))
    rec=torch.cat(dec).transpose(0,1).reshape(n,q)
    norm=rec.float().norm(dim=1).clamp_min(.1).reciprocal().half()
    return torch.cat(tables),torch.cat(indices).T.contiguous(),norm,(rec*norm[:,None])


def corrections(neg,labels,C,k,taus):
    totals={t:torch.zeros(len(C),device=C.device) for t in taus}
    classes=torch.arange(len(C),device=C.device)//k
    for lo in range(0,len(neg),256):
        sim=(neg[lo:lo+256]@C.T).float()
        mask=labels[lo:lo+len(sim),None]!=classes[None,:]
        for t in taus:
            totals[t]+=((t*sim).exp()*mask).sum(0)
    return {t:(v/len(neg)).clamp_min(.00001).log() for t,v in totals.items()}


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--dir',default='choice')
    p.add_argument('--scratch',default='.')
    p.add_argument('--fixed')
    p.add_argument('--k',type=int,default=64)
    a=p.parse_args()
    root=Path(a.scratch)
    dest=Path(a.dir)
    fixed=json.loads(Path(a.fixed).read_text()) if a.fixed else None
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    y=np.load(root/'fit_score_labels.npy').astype(int)
    order=torch.from_numpy(np.argsort(y,kind='stable')).cuda()
    edges=np.r_[0,np.cumsum(np.bincount(y,minlength=1000))]
    yt=torch.from_numpy(np.sort(y)).cuda()
    s=torch.from_numpy(np.load(root/'fit_scores.npy')).cuda()[order]
    h=torch.from_numpy(np.load(root/'appearance.npy')).cuda()[order]
    kernel=KernelDecision(dest,'cuda')
    kernel.head=DenseHead(kernel.head)
    param={k:kernel.params[k] for k in ['mean','sd','center','P']}
    param['hmean'],param['hP']=visual_axes(h,192)
    if not fixed:
        with np.load(root/'eval_scores.npz') as d:
            sv=torch.from_numpy(d['s']).cuda()
            yv=torch.from_numpy(d['y']).cuda()
        hv=torch.from_numpy(np.load(root/'eval_appearance.npy')).cuda()
        gx=st=None
        if 'gaxis' in kernel.params:
            from spatial_cache import read
            gx=read(['dev'])
        if 'submean' in kernel.params:
            st=torch.from_numpy(np.load(root/'eval_subtype.npy')).cuda()
        base=standard(torch.cat([kernel(sv[i:i+512],None if gx is None else gx[i:i+512],
                                      None if st is None else st[i:i+512]) for i in range(0,len(sv),512)]))
        print('kernel reference',int((base.argmax(1)==yv).sum()))
    gen=torch.Generator(device='cuda').manual_seed(0)
    rid=torch.randperm(len(s),generator=gen,device='cuda')[:24000]
    k=fixed['k'] if fixed else a.k
    best=-1
    t0=time.monotonic()
    for mix in ([fixed['mix']] if fixed else [0.,.3,.6]):
        z=torch.cat([joint_embedding(s[i:i+8192].float(),h[i:i+8192],param,mix) for i in range(0,len(s),8192)])
        C,lw=centroids(z,edges,k)
        book,codes,norm,rec=compress(C)
        taus=[fixed['tau']] if fixed else [12.,25.,45.,65.]
        cor=corrections(z[rid],yt[rid],rec,k,taus)
        if not fixed:
            zv=joint_embedding(sv,hv,param,mix)
        for tau in taus:
            for hub in ([fixed['hub']] if fixed else [0.,.55,1.]):
                logw=lw-cor[tau]*hub
                if not fixed:
                    parts=[]
                    for x in zv.split(256):
                        sim=(x@rec.T).float()
                        parts.append((tau*sim+logw).view(len(x),1000,k).logsumexp(2))
                    pred=standard(torch.cat(parts))
                for blend in ([fixed['blend']] if fixed else [.12,.28,.45,.7,1.]):
                    good=0 if fixed else int((((1-blend)*base+blend*pred).argmax(1)==yv).sum())
                    if good>best:
                        best=good
                        policy=dict(mix=mix,tau=tau,hub=hub,blend=blend,k=k)
                        data={**param,'book':book,'codes':codes,'norm':norm,'logw':logw}
                        best_data={k:v.cpu().numpy() for k,v in data.items()}
                        best_data.update(**policy)
                        best_cfg=policy
        print('density mix',mix,'best',best,best_cfg,round(time.monotonic()-t0,2))
    np.savez(dest/'density.npz',**best_data)
    if not fixed:
        Path('density_config.json').write_text(json.dumps(best_cfg,indent=2)+'\n')


if __name__=='__main__':
    with torch.inference_mode(): main()
