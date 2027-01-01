"""Regularized class-conditional Gaussian discriminant in Fisher coordinates."""
import numpy as np
import torch


def standardized(s):
    a = s-s.mean(1,keepdim=True)
    return a * (a.square().mean(1,keepdim=True)+1.e-8).rsqrt()


def transform(s,scale,center,T,warp):
    x = (s/scale).asinh() if warp else s
    return ((x-center).half() @ T).float()


def block_term(z,idx,cm,K):
    dx = (z[:,idx.long()]-cm).half().transpose(0,1).contiguous()
    return (-.5*(torch.bmm(dx,K).float()*dx.float()).sum(2)).T


class Decision:
    def __init__(self,file,device):
        with np.load(file) as d:
            self.warp,self.blend = bool(d['warp']),float(d['blend'])
            for name in ['scale','center','T','A','B','bias','idx','cm','K','baseA','baseb']:
                setattr(self,name,torch.from_numpy(d[name]).to(device))

    def __call__(self,s):
        z = transform(s,self.scale,self.center,self.T,self.warp)
        score = (z.half() @ self.A).float() + (z.square().half() @ self.B).float() + self.bias
        if self.K.numel():
            score += block_term(z,self.idx,self.cm,self.K)
        if self.blend:
            linear = (s.half() @ self.baseA).float()+self.baseb
            score = (1-self.blend)*standardized(score) + self.blend*standardized(linear)
        return score
