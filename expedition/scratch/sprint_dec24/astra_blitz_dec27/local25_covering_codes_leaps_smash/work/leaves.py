from cv import *
def mk(q,n,r,m):
 z,c=program(q,n,r,m)
 scale=10**12
 def node(s,l,p=()):
  w=[round(c[p+(i,)]*scale) for i in range(l+1)]
  if w[-1]==0:return None
  subs=[]
  for a in range(s):
   if w[-1]<=a*w[l-1]:break
   h=s-a
   if l==3:
    lam=round(c[p+(a,0)]*scale)
    v=max(lam*(3*h*(x+y)-4*x*y)-2*w[1]*max(x,y) for x in range(h+1) for y in range(h+1))
    point=lam*h**3-(h*v+1)//2
    subs.append(lam)
   else:
    chi=node(h,l-1,p+(a,))
    if not chi: break
    point=h*chi[0][-1]
    for i in range(l-1):w[i]=max(w[i],chi[0][i]+(h-1)*(chi[0][i-1] if i else 0))
    subs.append(chi)
   w[-1]=min(w[-1],point+w[l-1]*a)
  w[-1]=min(w[-1],len(subs)*w[l-1])
  return [w,subs]
 x=node(q,m)
 N=q**(n-m)*x[0][-1];L=sum(a*b for a,b in zip(x[0],shell(q,n,r,m)))
 print(q,n,r,m,z,(N+L-1)//L, len(str(x)),len(x[1]),flush=True)
 return x
if __name__=='__main__':
 import json
 out=[]
 for q,n,r in targets:
  m=r+1
  x=mk(q,n,r,m)
  out.append([q,n,r,m,x])
 json.dump(out,open('dual','w'))
