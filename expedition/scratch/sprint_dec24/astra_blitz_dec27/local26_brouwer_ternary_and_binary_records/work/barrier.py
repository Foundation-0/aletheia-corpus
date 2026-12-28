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
for a in range(1380,1420):
 for b in range(2070,2170):
  c=m*(m-1)//2-a-b
  t={10:m,1:2*a,2:2*b,4:2*c}
  if min(vals(t))>=0:print(t,vals(t));quit()
print('failed')
