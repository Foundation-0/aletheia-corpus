"""Additive spline and Gaussian landmark kernels in Fisher discriminant space."""
from pathlib import Path
import numpy as np
import torch
if __package__:
    from .weighting import Projection
else:
    from weighting import Projection


def embedding(s,mean,sd,center,P):
    r = (s-mean)/sd
    x = ((r/2).asinh()-center).half()
    z = (x@P).float()
    return z*(z.square().sum(1,keepdim=True)+1.e-9).rsqrt()


def subtype_coordinate(v,params):
    w=((v.float()-params['submean'])/params['subsd']).asinh()
    return w*(w.square().sum(1,keepdim=True)+1.e-8).rsqrt()


def empirical_scores(r,table):
    n=table.shape[1]
    loc=(((r/2).asinh()+2.4)*(n/6.2)-.5).clamp(0,n-1)
    left=loc.long()
    cols=torch.arange(r.shape[1],device=r.device)[None,:]
    a=table[cols,left].float()
    b=table[cols,(left+1).clamp_max(n-1)].float()
    return a+(loc-left)*(b-a)


def feature_map(s,params,gamma,knots,landmarks,g=None,sub=None):
    r = (s-params['mean'])/params['sd']
    parts=[r.half()]
    if 'iso' in params: parts.append(empirical_scores(r,params['iso']).half())
    if len(knots):
        # Linear splines with constant tails; raw scores provide a linear tail term.
        for u,v in zip(knots[:-1],knots[1:]):
            parts.append(((r-u)/(v-u)).clamp(0,1).half())
    global_coordinate=None
    if 'gaxis' in params:
        if g is None: raise ValueError('missing global spatial descriptor')
        if 'compactg' in params:
            if __package__: from .spatial import global_embedding
            else: from spatial import global_embedding
            global_coordinate=global_embedding(g,params)
        parts.append((global_coordinate if global_coordinate is not None else g).half())
    if 'submean' in params:
        v=(sub.float()-params['submean'])/params['subsd']
        parts.extend([v.half(),v.asinh().square().half()])
    if landmarks.numel():
        z=embedding(s,params['mean'],params['sd'],params['center'],params['P'])
        if 'gaxis' in params:
            if __package__: from .spatial import global_embedding
            else: from spatial import global_embedding
            gg=global_coordinate if global_coordinate is not None else global_embedding(g,params)
            z=torch.cat([z*(.72**.5),gg*(.28**.5)],1)
        if 'submean' in params:
            z=torch.cat([z*(.8**.5),subtype_coordinate(sub,params)*(.2**.5)],1)
        cos=(z.half()@landmarks).float()
        ker=(gamma*(cos-.35)).exp()
        ker*= (ker.square().mean(1,keepdim=True)+1.e-9).rsqrt()
        parts.append(ker.half())
    x=torch.cat(parts,1)
    pad=(-x.shape[1])%128
    return torch.cat([x,x.new_zeros((len(x),pad))],1) if pad else x


def standard(s):
    a=s-s.mean(1,keepdim=True)
    return a*(a.square().mean(1,keepdim=True)+1.e-8).rsqrt()


def base_score(s,A,b):
    return s*A+b if A.ndim==1 else (s.half()@A).float()+b


class KernelDecision:
    def __init__(self,directory,device):
        path=Path(directory)
        with np.load(path/'kernel.npz') as d:
            self.params={k:torch.from_numpy(d[k]).to(device) for k in ['mean','sd','center','P']}
            if 'gaxis' in d:
                self.params.update({k:torch.from_numpy(d[k]).to(device) for k in ['gaxis','gscale','gmean']})
            if 'compactg' in d: self.params['compactg']=True
            if 'submean' in d:
                self.params.update({k:torch.from_numpy(d[k]).to(device) for k in ['submean','subsd']})
            if 'iso' in d: self.params['iso']=torch.from_numpy(d['iso']).to(device)
            self.base_iso=float(d['base_iso']) if 'base_iso' in d else 0.
            self.cooccurrence=bool(d['cooccurrence']) if 'cooccurrence' in d else False
            self.landmarks=torch.from_numpy(d['landmarks']).to(device)
            self.landmark_scale=torch.from_numpy(d['landmark_scale']).to(device) if 'landmark_scale' in d else None
            self.knots=d['knots'].tolist()
            self.gamma,self.blend=float(d['gamma']),float(d['blend'])
            self.baseA=torch.from_numpy(d['baseA']).to(device)
            self.baseb=torch.from_numpy(d['baseb']).to(device)
        self.head=Projection(path/'kernel_head.npz',device)

    def __call__(self,s,g=None,sub=None):
        if self.cooccurrence:
            if __package__: from .cooccurrence import expand
            else: from cooccurrence import expand
            g=expand(g)
        points=self.landmarks if self.landmark_scale is None else self.landmarks.half()*self.landmark_scale
        h=feature_map(s,self.params,self.gamma,self.knots,points,g,sub)
        score=self.head(h)
        if self.blend:
            base=base_score(s,self.baseA,self.baseb)
            base=standard(base)
            if self.base_iso:
                e=empirical_scores((s-self.params['mean'])/self.params['sd'],self.params['iso'])
                base=(1-self.base_iso)*base+self.base_iso*standard(e)
            score=(1-self.blend)*standard(score)+self.blend*base
        return score
