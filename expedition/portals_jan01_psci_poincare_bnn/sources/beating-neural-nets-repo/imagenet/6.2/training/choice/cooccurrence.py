"""Second-order pooling and spatial self-similarity of fixed grid histograms."""
import torch


def signed_root(v):
    t=v.float().sign()*v.float().abs().sqrt()
    return (t*(t.square().mean(1,keepdim=True)+1.e-7).rsqrt()).half()


def expand(g):
    blocks=[]
    for start,width in [(0,8),(640,8),(1280,8),(1920,16),(3200,28),(5960,4)]:
        blocks.append(g[:,start:start+64*width].reshape(len(g),width,64))
    x=torch.cat(blocks,1).float()
    x=(x-x.mean(2,keepdim=True)).half()
    cov=(x@x.transpose(1,2)).float()/64.
    row,col=torch.triu_indices(72,72,device=g.device)
    channels=signed_root(cov[:,row,col])
    z=(x.float()*(x.float().square().sum(1,keepdim=True)+.003).rsqrt()).half()
    pair=z.transpose(1,2)@z
    row,col=torch.triu_indices(64,64,offset=1,device=g.device)
    space=signed_root(pair[:,row,col])
    return torch.cat([g,channels,space],1)
