import sys, os
sys.path.insert(0,os.getcwd())
import wd_csd_v6_triton as w
import torch, dataclasses
k=torch.ones((1,1,32,64));q=torch.ones((1,2,64));idx=w.build_v6_index(k,k)
for t in [idx.k.transpose(2,3), idx.k.view(torch.uint8)]:
 w._verify_index(dataclasses.replace(idx,k=t));print("accepted K",t.shape,t.stride(),t.dtype)
for x in ([-1],[[2**32+9,0]],[[33,-2]],[[1.1,1.9]]):
 print("bound",x,w.bind_v6_decode(q,idx,lengths=torch.tensor(x)).len_t)
print("zero clusters",w.build_v6_index(k[:,:,:0],k[:,:,:0]).c)
