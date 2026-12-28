from four import *
from scipy.sparse import coo_matrix
def tree(q,n,r,m,base=3):
 rows=[];cols=[];vals=[];rhs=[]
 V={}
 def add(*terms,b=0):
  for i,c in terms:
   if c: rows.append(len(rhs));cols.append(i);vals.append(c)
  rhs.append(b)
 def gen(q,m,p=()):
  j=len(V)
  for i in range(m+1):V[*p,i]=j+i
  if m==base:
   for x in pts3(q) if m==3 else [(i*i,q-i) for i in range(q+1)]:
    add((j+m,1),*((j+i,-a) for i,a in enumerate(x)))
  else:
   add((j+m,1),(j+m-1,-q))
   for s in range(q,0,-1):
    k=gen(s,m-1,p+(q-s,))
    add((j+m,1),(j+m-1,s-q),(k+m-1,-s))
    for i in range(m-1):
     add((k+i,1),(k+i-1,s-1 if i else 0),(j+i,-1))
  return j
 gen(q,m)
 v=shell(q,n,r,m)
 A=coo_matrix((vals,(rows,cols)),shape=(len(rhs),len(V))).tocsr()
 lp=linprog(v+[0]*(len(V)-m-1),A_ub=A,b_ub=rhs,bounds=[(0,1)]*m+[(1,1)]+[(0,1)]*(len(V)-m-1),options={'threads':1})
 return math.ceil(q**(n-m)/lp.fun-1e-7),{k:lp.x[i] for k,i in V.items() if lp.x[i]}
if __name__=='__main__':
 for (q,n,r),(lo,hi) in sorted(P.items()):
  if q<4 or r<2 or r>6 or n-r<3 or n<6:continue
  if q>10 and r!=4: continue
  for m in range(5,min(n,8 if q<=5 else 6 if q<=9 else 5)+1):
   z,c=tree(q,n,r,m)
   if z*1.017>lo:print(q,n,r,lo,m,z,round(z/lo,4),len(c),flush=True)
