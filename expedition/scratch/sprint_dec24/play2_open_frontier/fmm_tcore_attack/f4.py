import json,random,itertools
T=json.load(open('ref.json'))['T_core']
def mul(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a>=q:a^=irr
 return r
def prod(a,b):
 l=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):l[i+j]^=m[x][y]
 return l
def rem(a,b):
 a=a.copy()
 while len(a)>=len(b):
  s=m[a[-1]].index(0) if False else m[b[-1]].index(a[-1])
  for i,c in enumerate(reversed(b)):a[-i-1]^=m[s][c]
  a.pop()
 while a and not a[-1]:a.pop()
 return a
def check(P):
 if not P[-1]:return False
 a=[0,1]
 for _ in range(4):
  for _ in range(q.bit_length()-1):a=rem(prod(a,a),P)
  b=P;c=a+[0]*(2-len(a));c[1]^=1
  while c and c[-1]==0:c.pop()
  while c:b,c=c,rem(b,c)
  if len(b)!=1:return False
 return True
def pencil(A,B):
 D={0:[1]}
 for i in range(8):
  E={}
  for t,l in D.items():
   for j in range(8):
    if t>>j&1:continue
    a,b=A[i][j],B[i][j]
    z=E.setdefault(t|1<<j,[0]*(i+2))
    for h,v in enumerate(l):
     z[h]^=m[a][v];z[h+1]^=m[b][v]
  D=E
 return D[255]
from functools import reduce
g=random.Random(448)
for k in range(3):
 def draw():
  x=[g.randrange(q) for i in range(8)]
  return x,[[reduce(int.__xor__,[x[h] for h in range(8) if T[(h,i,j)[-k]][(h,i,j)[1-k]][(h,i,j)[2-k]]%2],0) for j in range(8)] for i in range(8)]
 for q,irr in [(4,7),(8,11),(16,19)]:
  m=[[mul(a,b) for b in range(q)] for a in range(q)]
  for _ in range(80):
   a,A=draw();b,B=draw();P=pencil(A,B)
   if check(P):print(k,q,a,b,P);break
  else:continue
  break
