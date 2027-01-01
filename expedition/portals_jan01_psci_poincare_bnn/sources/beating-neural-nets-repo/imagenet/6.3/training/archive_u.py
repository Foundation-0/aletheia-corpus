"""Serialize the single discriminant and a signed likelihood expansion."""
from encode_u import *
import encode_u
def pack(x,bits):
    assert x.dtype==t.uint8 and int(x.max())<1<<bits
    n=8//bits
    a=x.contiguous().view(len(x),n,-1)
    z=a[:,0].clone()
    for j in range(1,n):z|=a[:,j]<<(bits*j)
    return z

def disc(U,w,mu,nlow=52,power=.8,separate=True):
    p,mag,levels,W=codes(w,U,nlow,power,separate,collect=True)
    lo=p['low'].long()
    hi=t.ones(encode_u.pwidth,device=w.device,dtype=t.bool)
    hi[lo]=False
    hi=hi.nonzero().flatten()
    raw=levels.T.contiguous().view(1000,-1,encode_u.pwidth)
    p.update(hi=hi.short(),one=pack(raw.index_select(2,lo),1),
             two=pack(raw.index_select(2,hi),2),center=mu.half())
    return p,mag,W
def density(z,y,sd,b,mag,width=512,floor=1.,rank=32,exp=1.35,upper=4.,strength=.25,frequency=.5,nneg=4,metric=.15):
    x=(z+b)/sd**exp
    x.scatter_(1,y[:,None],0.)
    x=norm(x)
    raw,f=stats(x,y,width,nneg,upper,False,True)
    base=estimate(raw,floor)
    result=coords(base,metric)
    p=quant(result,rank,4)
    h=p.pop('directions')
    p.update(quads=pack((h+7.5).byte(),4),freq=f*frequency,gain=mag/sd**exp)
    return p,dict(upper=upper,strength=strength)
