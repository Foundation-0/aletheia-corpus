from tree import *
targets=[(7,9,4),(8,7,3),(8,10,5),(9,10,5),(10,7,3)]+[(q,8,4) for q in range(11,17)]
def program(q,n,r,m):
 rows=[];cols=[];vals=[];rhs=[]
 V={}
 def add(*terms,b=0):
  for i,c in terms:
   if c: rows.append(len(rhs));cols.append(i);vals.append(c)
  rhs.append(b)
 def gen(q,m,p=()):
  j=len(V)
  for i in range(m+1):V[*p,i]=j+i
  add((j+m,1),(j+m-1,-q))
  if m==3:
   for s in range(q,0,-1):
    l=len(V)
    V[*p,q-s,0]=l
    V[*p,q-s,1]=l+1
    add((l,1),(j,-1))
    add((j+3,2),(j+2,-2*(q-s)),(l,-2*s**3),(l+1,s))
    for a in range(1,s+1):
     add((l,6*s*a-4*a*a),(j+1,-2*a),(l+1,-1))
    add((l,3*s*s),(j+1,-2*s),(l+1,-1))
  else:
   for s in range(q,0,-1):
    k=gen(s,m-1,p+(q-s,))
    add((j+m,1),(j+m-1,s-q),(k+m-1,-s))
    for i in range(m-1):
     add((k+i,1),(k+i-1,s-1 if i else 0),(j+i,-1))
  return j
 gen(q,m)
 v=shell(q,n,r,m)
 A=coo_matrix((vals,(rows,cols)),shape=(len(rhs),len(V))).tocsr()
 lp=linprog(v+[0]*(len(V)-m-1),A_ub=A,b_ub=rhs,bounds=[(0,1)]*m+[(1,1)]+[(0,None)]*(len(V)-m-1),options={'threads':1})
 return math.ceil(q**(n-m)/lp.fun-1e-7),{k:lp.x[i] for k,i in V.items()}
if __name__=='__main__':
 for q,n,r in targets:
  for m in range(4,min(5,r+1)+1):
   z,c=program(q,n,r,m)
   print(q,n,r,m,P[q,n,r][0],z,flush=True)
