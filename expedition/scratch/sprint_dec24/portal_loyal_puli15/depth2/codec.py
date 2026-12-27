"""Glimmer text checkpoint. Each 128 ternary weights uses one byte of log scale, eight 2-bit gain indices and 128 base-3 digits."""
import torch,math
from functools import lru_cache
import torch.nn.functional as F
@lru_cache(None)
def had(device):
 a=torch.ones(1,1,device=device)
 for _ in range(9):a=torch.cat([torch.cat([a,a],1),torch.cat([a,-a],1)],0)
 return a/math.sqrt(512)
def rot(x):return (x.reshape(-1,512)@had(x.device)).view_as(x)
def pack4(x):return (x[:,::2]|(x[:,1::2]<<4)).contiguous()
def unpack4(x):return torch.stack((x&15,x>>4),-1).flatten(1)
def pack3(x):
 a=x.view(x.shape[0],-1,8).int(); y=sum(a[:,:,i]<<(3*i) for i in range(8))
 return torch.stack([y,y>>8,y>>16],-1).byte().flatten(1)
def unpack3(x):
 a=x.view(x.shape[0],-1,3).int()
 y=a[:,:,0]|a[:,:,1]<<8|a[:,:,2]<<16
 return torch.stack([(y>>(3*i))&7 for i in range(8)],-1).to(torch.uint8).flatten(1)
def packT(x):
 y=F.pad((x.flatten()+1).byte(),(0,(-x.numel())%5)).view(-1,5)
 return (y[:,0]+3*y[:,1]+9*y[:,2]+27*y[:,3]+81*y[:,4])
def unpackT(x,shape):
 v=torch.stack([x//m%3 for m in (1,3,9,27,81)],1)
 return v.flatten()[:math.prod(shape)].view(shape).float()-1
def unpack(d,k,raw=False):
 if k in d:return d[k]
 code=d[k+'.q']; scale=d[k+'.s']
 if k+'.g' in d:
  shape=(scale.shape[0],scale.shape[1]*128)
  trits=unpackT(code,shape)
  g=d[k+'.g']
  lut=torch.tensor([.62,.86,1.12,1.48],device=g.device)
  gi=torch.stack([g>>(2*i)&3 for i in range(4)],-1).flatten(1).long()
  gains=lut[gi]
  sc=torch.exp2((scale.float()-128)/24)*d[k+'.r'].float()
  block=(trits.reshape(-1,16)*gains.view(-1,1)).view(*scale.shape,128)
  if raw:return block,sc
  w=(block*sc.unsqueeze(-1)).view(shape)
 else:
  bits=3 if 'embed_tokens' in k else 4
  a=(unpack3 if bits==3 else unpack4)(code)
  w=((a.float()-(2**bits-1)/2).view(*scale.shape,-1)*scale.float().unsqueeze(-1)).flatten(1)
 if k+'.d' in d:w=rot(w)*d[k+'.d'].float()
 if k+'.A' in d:w.addmm_(d[k+'.B'].float(),d[k+'.A'].float())
 return w.bfloat16()
def decode(d):
 return {k:unpack(d,k) for k in dict.fromkeys(k.split('.weight')[0]+'.weight' for k in d)}
