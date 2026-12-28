from scan import *
from functools import cache
cw,qa=tables()
@cache
def ub(n,d,w):
 if w<0 or w>n:return 0
 w=min(w,n-w)
 if 2*w<d:return 1
 if w==d//2:return n//w
 return min(n*ub(n-1,d,w-1)//w,n*ub(n-1,d,w)//(n-w),int(solve(cwlp(n,d,w))[0]),plot(n,d,w))
def plot(n,d,w):
 t=w-d//2
 if w*w<=n*t:return 10**20
 M=n*(w-t)//(w*w-n*t)
 while M:
  j=M*w//n
  if 2*j*M*w-n*j*(j+1)<=M*(M-1)*t:return M
  M-=1
def extra(n,d,w,fn=ub):
 t=w-d//2
 xx=[*range(t+1)]
 out=[]
 for j in range(t+1):
  cap=fn(n-w,d-2*(t-j),w-j) if False else fn(n-w,d,w-j)
  out.append([C(w,j)*cap]+[-int(x==j) for x in xx])
 for j in range(1,t+1):
  out.append([C(w,j)*(fn(n-j,d,w-j)-1)]+[-C(x,j) for x in xx])
 return out
for (n,d,w),(a,b) in sorted(cw.items(),key=lambda e:e[0][1:]):
 if (n,d,w) in excl or not b or a==b:continue
 v,u=solve(cwlp(n,d,w)+extra(n,d,w))
 if int(v)<b or ub(n,d,w)<b:print('cw',n,d,w,b,ub(n,d,w),v,[(i,str(x)) for i,x in u],flush=True)
