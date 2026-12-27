import sys; sys.path.insert(0,'.')
from tile_common import *
for t in TOPS:
 n=load(t); nm=n['names']
 print(t,len(n["cells"]))
 for regs in [('ar','br'),('acc',),('v',)]:
  if regs[0] not in nm: continue
  h,l=arrival(n,{b:0 for r in regs for b in nm[r]})
  din=[x[2][0] for x in n["cells"] if x[3] in nm["acc"]]
  print(regs,max(h[b] for b in din if b in h),min(l[b] for b in din if b in l))
 if 'nz' in nm:
  h,l=arrival(n,{b:0 for k in 'ab' for b in n["ports"][k][1]})
  print('nz',[(h.get(b),l.get(b)) for b in nm["nz"]+nm["tnz"]])
