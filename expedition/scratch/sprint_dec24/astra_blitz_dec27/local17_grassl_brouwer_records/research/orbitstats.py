from collections import Counter
from pathlib import Path
import subprocess
root=Path('deliverable/data')
for n in [57,60]:
 cand={int(x,16) for x in subprocess.run(['./pp',str(n),'8','0'],stdin=open('base%d'%n),capture_output=True).stderr.split()}
 xset={int(x,2)for x in (root/f'code{n}.txt').read_text().split()}
 def shift(x):
  b=x>>56
  y=(((b<<1)&15)+(b>>3))<<56 if n==60 else b<<56
  for p in range(56):
   c=p%7*8+p//7
   dest=(c-1)%56
   y|=((x>>p)&1)<<(dest%8*7+dest//8)
  return y
 def shape(x):return ''.join(map(str,sorted([((x>>i)&127).bit_count()for i in range(0,56,7)],reverse=True))).rstrip('0')+'+'+str((x>>56).bit_count())
 print(n,len(cand),len(cand & xset),Counter(map(shape,cand)),Counter(map(shape,cand&xset)))
 for x in sorted(cand):
  if x not in cand:continue
  preimage=x
  orb={x}
  while (x:=shift(x))!=preimage:orb.add(x)
  if not orb <= cand: raise RuntimeError('orbit')
  print(len(orb),shape(x),len(orb&xset),min((x^y).bit_count() for y in orb-{x}))
  cand-=orb
