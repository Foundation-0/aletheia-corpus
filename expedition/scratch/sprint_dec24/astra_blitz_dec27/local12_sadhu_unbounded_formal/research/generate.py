import itertools as it
from pathlib import Path
def maps(p):
 for a,b,c,d in it.product(range(p),repeat=4):
  if (a*d-b*c)%p==1:
   v=[]
   for x in range(p+1):
    u,w=(a*x+b,c*x+d) if x<p else (a,c)
    v.append(u*pow(w,-1,p)%p if w%p else p)
   yield tuple(v)
def mask(L):return sum(1<<x for x in L)
def witt(p,k):
 G=set(maps(p))
 for B in it.combinations(range(3,p+1),k-3):
  D=sorted({mask(g[i] for i in (0,1,2)+B) for g in G})
  if len(D)==(132 if p==11 else 759) and all((x&D[0]).bit_count()<5 for x in D[1:]):return D
 raise ValueError(p)
def sqs(m):return [mask((a,b,c,a^b^c)) for a,b,c in it.combinations(range(m),3) if c<a^b^c]
Q=[27,45,54,78,113,149,170,195,216,228,284,291,325,338,360,390,393,432,519,568,585,596,610,652,658,673,778,785,804,960]
P=[47,94,188,241,279,376,395,453,482,107,179,205,214,309,345,358,410,428,541,570,628,647,744,782,835,929,976,595,613,665,678,714,809,818,844,916]
F=next(list(map(int,s.split()[2:])) for s in open('found') if s.startswith('4 22 '))
A=Q[:25]
B=P[1:]+[15,35]
W=witt(11,6)
dd=dict(sqs8=sqs(8),sqs16=sqs(16),quad=Q,pent=P,seed=F,early=A,endpoint=B,witt=W)
def out(d):
 for k,v in d.items():Path('deliverable/data/'+k+'.txt').write_text(' '.join(map(str,v))+'\n')
out(dd)
with open('work/Defect/Blocks.lean','w') as f:
 print('import Defect.Core\nnamespace Defect\n',file=f)
 for k,v in dd.items():
  print('def '+k+' : L := [',file=f)
  print(',\n'.join('  '+','.join(map(str,v[i:i+12])) for i in range(0,len(v),12))+']\n',file=f)
 print('end Defect',file=f)
out(dict(derived=[v>>1 for v in W if v%2],octads=witt(23,8)))
