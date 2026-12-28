from poly import *
def mul(a,b):
 c=0
 while b:
  if b&1:c^=a
  a<<=1
  if a&64:a^=0b1001001
  b>>=1
 return c
def power(a,n):
 r=1
 for _ in range(n%63):r=mul(r,a)
 return r
def ev(row,vals):
 y=0
 for r in row:
  a=1
  for u,k in zip(vals,r):a=mul(a,power(u,k))
  y^=a
 return y
for t,s,seed in [(984,'X',192),(984,'Z',26),(210,'X',11),(210,'Z',11)]:
 h=get(t,s)
 r,v,p=reduce(h,[set()for _ in h[0]],seed)
 print(t,s,p)
 if t==984:continue
 V=2
 R=8
 U=mul(R,power(1^V,-1)) if s=='X' else R^4
 Y=mul(R,mul(4,power(U,-1)))
 print('UVY',U,V,Y)
 for W in range(1,64):
  res=[ev(row,(U,V,W,Y))for row in r[-1]]
  if res[2]==0:print(W,res)
