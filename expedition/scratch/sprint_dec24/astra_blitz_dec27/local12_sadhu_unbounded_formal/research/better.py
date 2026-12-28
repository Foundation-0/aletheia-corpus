from pathlib import Path
from collections import Counter
p=Path("deliverable/data")
def read(name):
 return [int(i) for i in (p/(name+'.txt')).read_text().split()]
B={}
for line in (p/'bases.txt').read_text().splitlines():
 l,q,*w=map(int,line.split())
 B[l,q]=w
Q=read('quad')
P=read('pent')
F={}
for line in (Path('found6').read_text()+Path('found7').read_text()).splitlines():
 l,q,*w=map(int,line.split())
 F[l,q]=w
F[1,1]=read('early')
F[5,29]=[15,15,464,720,960,828,47,199,775,91,203,307,659,787,355,675,157,781,117,341,405,661,613,613,421,569,569,345,425,425,713,841,241,961,62,782,182,310,598,598,678,454,454,602,410,410,362,618,682,906,242,866,348,668,236,364,716,932,248,880,944]
F.setdefault((2,11),[43,481,364,625,404,614,55,199,676,712,250,93,852,180,824,653,773,930,293,398,338,659,542,409,843])
def e(w):return sum(x.bit_count() for x in w)
def best(l,n):
 choices=[]
 for (k,b),w in (B|F).items():
  for j in range((l-k)//3+1):
   t=w+P*j+Q*(l-k-3*j)
   choices.append((sorted(t,key=int.bit_count,reverse=True)+[3]*n)[:n])
 return max(choices,key=e)
ls=(p/'grid.tsv').read_text().splitlines()
t=[ls[0]];out=[]
for line in ls[1:]:
 l,c,n,v,s,lo,hi=line.split()
 if s!='exact':
  a=best(int(l),int(n))
  lo=e(a)
  if lo>int(hi):raise ValueError(line,lo)
  if lo==int(v):raise ValueError('new equality',line)
  out.append(' '.join([l,str(int(c)//3)]+list(map(str,a))))
 t.append('\t'.join(map(str,[l,c,n,v,s,lo,hi])))
(p/'grid.tsv').write_text('\n'.join(t)+'\n')
(p/'lower.txt').write_text('\n'.join(out)+'\n')
