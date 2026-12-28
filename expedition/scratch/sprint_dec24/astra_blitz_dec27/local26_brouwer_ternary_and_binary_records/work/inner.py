from math import perm, comb
n,w=30,10
def j(k,x):
 return sum((-1)**h*comb(k,h)*perm(x,k-h)*perm(10+x,k-h)*perm(10-x,h)**2 for h in range(k+1))
m=156
def vals(t):
 spec=[sum(z*j(k,x) for x,z in t.items()) for k in range(1,11)]
 proj=[]
 for k in range(1,11):
  slots=comb(n,k); uses=m*comb(w,k); b=uses//slots
  proj.append(sum(z*comb(x,k) for x,z in t.items())-((2*b+1)*uses-slots*b*(b+1)))
 return spec+proj
for g in (0,2,4):
 for c in range(17120,17161,2):
  if g+4*c-68560 not in range(6):continue
  for a in range(2400,3201,2):
   b=m*(m-1)-c-a-g
   t={10:m,1:a,2:b,3:g,4:c}
   if min(v:=vals(t))>=0:print(t,v[0:3],v[11:13],v[11]-750)
