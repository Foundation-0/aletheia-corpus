"""A seeded sparse random projection for appearance distances."""
import numpy as np
import torch


class Sketch:
    def __init__(self,d,q,device):
        rng=np.random.default_rng(0)
        self.index=torch.from_numpy(rng.permutation(d).astype(np.int32)).to(device)
        self.sign=torch.from_numpy((2*rng.integers(0,2,size=d)-1).astype('f2')).to(device)
        self.q=q

    def __call__(self,x):
        v=x[:,self.index]*self.sign
        pad=(-v.shape[1])%self.q
        if pad:
            v=torch.cat([v,v.new_zeros((len(v),pad))],1)
        return v.view(len(v),-1,self.q).sum(1,dtype=torch.float32).half()
