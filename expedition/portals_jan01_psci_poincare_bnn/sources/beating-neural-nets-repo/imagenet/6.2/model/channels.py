"""Shared Fisher discriminant directions within each visual vocabulary."""
import numpy as np
import torch

WIDTHS={'shape':(256,(64,64,16)),'color':(192,(56,56,16)),
        'region':(192,(120,120,16)),'opponent':(384,(72,32,16,9)),
        'opregion':(192,(120,120,16))}


def word_tensor(x,name):
    k,widths=WIDTHS[name]
    return torch.cat([u.reshape(len(x),k,w) for w,u in
                      zip(widths,x.split([k*w for w in widths],1))],2)


class ChannelMap:
    def __init__(self,file,streams,ranks,device):
        self.streams=list(streams)
        self.sizes=[WIDTHS[name][0]*sum(WIDTHS[name][1]) for name in streams]
        self.axes=[]
        with np.load(file) as d:
            for name in streams:
                r=ranks.get(name)
                P=torch.from_numpy(d[name][:,:r].copy()).to(device) if r else None
                self.axes.append(P)

    def apply(self,parts):
        out=[]
        for x,P,name in zip(parts,self.axes,self.streams):
            if P is None:
                out.append(x)
            else:
                t=word_tensor(x,name)
                out.append((t@P).reshape(len(x),-1))
        return torch.cat(out,1)
