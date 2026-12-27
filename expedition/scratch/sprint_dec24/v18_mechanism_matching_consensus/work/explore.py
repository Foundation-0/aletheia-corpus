import sys, itertools, importlib.util, random
from fractions import Fraction as F
sp=importlib.util.spec_from_file_location("ck","mechanism_consensus_cert_checker.py");CK=importlib.util.module_from_spec(sp);sp.loader.exec_module(CK)
# attack on king n=3 f=1: single liar, search
n,f=3,1
random.seed(1)
found=None
for liar in range(3):
  # message by round: only entries from liar to 2 honest: 3^2 per round, 6 rounds -> 531441
  hon=[i for i in range(3) if i!=liar]
  for inp in itertools.product((False,True),repeat=3):
    for m in itertools.product(list(itertools.product((None,False,True),repeat=2)),repeat=6):
      msgs=[[[None]*3 for _ in range(3)] for _ in range(6)]
      for t in range(6):
        for h,v in zip(hon,m[t]): msgs[t][liar][h]=v
      vals=CK.king_run(3,1,{liar},list(inp),msgs)
      if vals[hon[0]]!=vals[hon[1]]:
        found=(liar,inp,m,vals);break
    if found:break
  if found:break
print(found)
