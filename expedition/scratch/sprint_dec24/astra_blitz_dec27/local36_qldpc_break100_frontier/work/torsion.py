from hunt import *
from itertools import product
def rank(t,p):
 key,c,f,m,_=data(t,p)
 for u in product(range(p),repeat=m):
  if next((v for v in u if v),0)!=1:continue
  h=ls['evaluate'](f,u,p)
  res=[]
  for side,rows in h.items():
   b={}
   for row in rows:
    for i in range(p):
     mask=sum(1<<(p*j+(i+s)%p)for j,s in row)
     while mask and mask.bit_length() in b:mask^=b[mask.bit_length()]
     if mask:b[mask.bit_length()]=mask
   res.append(len(rows)*p-len(b))
  if sum(res):print(t,p,u,res)
if __name__=='__main__':
 for t in (210,984,154):
  for p in (3,5,7):rank(t,p)
