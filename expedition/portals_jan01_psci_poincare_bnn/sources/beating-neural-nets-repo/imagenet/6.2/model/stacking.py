"""A cross-fitted multiclass Fisher discriminant on individual view responses."""
import numpy as np
import torch


def design(scores,mean,sd):
    fused,full,crop=((scores.float()-mean)/sd).unbind(1)
    a,b,c=[(v/2).asinh() for v in (fused,full,crop)]
    def confidence(x):
        top=x.topk(5,dim=1).values
        return ((top[:,:1]-top[:,1:].mean(1,keepdim=True))/4).tanh()
    parts=[fused,full,crop,a,b,c,(full-crop).abs(),b*c,
           (full-2).clamp(0,4),(crop-2).clamp(0,4),(fused-5).clamp(0,8),
           confidence(full)*full,confidence(crop)*crop]
    return torch.cat(parts,1).half()


class Stacking:
    def __init__(self,file,device):
        with np.load(file) as z:
            for key in z:
                setattr(self,key,torch.from_numpy(z[key]).to(device))

    def apply(self,x):
        v=((x-self.center)/self.scale).half()
        b=len(v)
        diagonal=(v.reshape(b,-1,1000)*self.diagonal).sum(1,dtype=torch.float32)
        s=(v[:,self.indices.long()]*self.values).sum(2,dtype=torch.float32)*self.vscale
        u=v@(self.left.half()*self.lscale)
        return diagonal+s+u.float()@(self.right.float()*self.rscale)+self.bias

    def __call__(self,s,params):
        return self.apply(design(s,params['mean'],params['sd']))
