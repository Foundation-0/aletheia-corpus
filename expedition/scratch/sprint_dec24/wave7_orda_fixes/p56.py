import sys, os
sys.path.insert(0,os.getcwd())
from wd_csd_v6_triton import *
import torch
import numpy as np
np.seterr(all='ignore')
for a,qv,s in [(-1.,1.,1e37),(-1e25,1e15,None),(-1.,1.,None),(-1.,1.,1e37)]:
 k=torch.full((1,1,32,64),a);v=torch.ones_like(k);q=torch.full((1,1,64),qv)
 for mixed in (False, True):
  if mixed:
   k=torch.cat([k,torch.zeros_like(k)],2);v=torch.cat([v,5*v],2)
  idx=build_v6_index(k,v)
  o,i=decode_v6(q,idx,scale=s,max_splits=1)
  print(a,qv,s,mixed,o[0,0,0],i['poison'],i['ub'],i['counts'])
