"""From the full response matrix to one restricted conditional likelihood."""
from compact import *
from relevance import focused

def statistics(raw,y,sd,exp,upper,restore,width,r,nneg,floor,which="mean"):
    x=raw/sd**exp
    x.scatter_(1,y[:,None],0.)
    x.div_(x.std(1,keepdim=True))
    neg=x.topk(nneg).indices
    return reduce_density(focused(x.clamp(-2.,upper),y,neg,width,r,restore,which,floor))

def calibrated(par,mag,sd,z,y,exp=1.75,upper=4.,restore=0.,width=64,r=8,nneg=4,
               floor=.5,strength=.35,eta=0.,freq=.5,which="mean"):
    table=cal(z,y,sd,exp,5,freq,eta)
    p=dict(par,gain=mag/sd**exp,freq=table["freq"])
    if eta:p.update(table=table['table'])
    if strength:p.update(statistics(z,y,sd,exp,upper,restore,width,r,nneg,floor,which))
    return p,dict(strength=strength,upper=upper,eta=eta/144.)

