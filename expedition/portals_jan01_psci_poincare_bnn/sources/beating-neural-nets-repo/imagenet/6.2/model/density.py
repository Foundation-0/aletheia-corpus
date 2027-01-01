"""Product-quantized class-conditional angular kernel density estimates."""
from pathlib import Path
import numpy as np
import torch
import triton
import triton.language as tl
if __package__:
    from .kernel_map import embedding,standard
else:
    from kernel_map import embedding,standard


def visual_embedding(h,mean,P):
    z=((h.float()-mean).half()@P).float()
    return z*(z.square().sum(1,keepdim=True)+1.e-9).rsqrt()


def joint_embedding(s,h,param,mix):
    sem=embedding(s,param['mean'],param['sd'],param['center'],param['P'])
    if not mix:
        return sem.half()
    app=visual_embedding(h,param['hmean'],param['hP'])
    return torch.cat([sem*(1-mix)**.5,app*mix**.5],1).half()


@triton.jit
def _lookup(Table,Codes,Out,G:tl.constexpr,NG:tl.constexpr,BP:tl.constexpr):
    p=tl.program_id(0)*BP+tl.arange(0,BP)
    g=tl.arange(0,NG)
    q=tl.load(Codes+p[:,None]*G+g[None,:],g[None,:]<G,0).to(tl.int32)
    t=tl.load(Table+g[None,:]*256+q,g[None,:]<G,0).to(tl.float32)
    tl.store(Out+p,tl.sum(t,1))


class Density:
    def __init__(self,file,device,shared=None):
        with np.load(file) as d:
            names=['mean','sd','center','P']
            if shared is None and 'P' not in d:
                with np.load(Path(file).parent/'kernel.npz') as kfile:
                    shared={k:torch.from_numpy(kfile[k]).to(device) for k in names}
            self.param=dict(shared) if shared is not None else {k:torch.from_numpy(d[k]).to(device) for k in names}
            self.param.update({k:torch.from_numpy(d[k]).to(device) for k in ['hmean','hP'] if k in d})
            self.book,self.codes,self.norm,self.logw=[torch.from_numpy(d[k]).to(device) for k in ['book','codes','norm','logw']]
            self.mix,self.tau,self.blend=[float(d[k]) for k in ['mix','tau','blend']]

    def __call__(self,s,h):
        z=joint_embedding(s,h,self.param,self.mix)
        g,_,d=self.book.shape
        tab=torch.bmm(self.book,z.view(g,d,1)).view(g,256)
        sim=torch.empty(self.codes.shape[0],device=s.device)
        _lookup[(len(sim)//32,)](tab,self.codes,sim,g,triton.next_power_of_2(g),32)
        score=(self.tau*sim*self.norm+self.logw).view(1,1000,-1)
        return score.logsumexp(2)
