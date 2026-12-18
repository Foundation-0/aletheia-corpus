from math import prod,isqrt
from fractions import Fraction as F
ps=[i for i in range(2,10000) if all(i%j for j in range(2,isqrt(i)+1))]
q=ps[3:]
n=205
M=prod(q[:n])
T=10**7
L=10**35
s=[0]
for p in q:s.append(s[-1]+L//p)
def gap(a,b,x):
    # minimum |D*a - b*p| over 0<D<=x
    a%=b
    u,v=0,1
    while a and v<=x:
        c,r=divmod(b,a)
        u,v=v,c*v+u
        b,a=a,r
    return b if v>x else 0
def sweep(k,j,h):
    e=k-n+h-j
    if e<0:return
    low=6*L//5-L//10**20-j*(L//T)-k
    if s[n-h]+s[n+e]-s[n]<low:return
    cap=[]
    for i in range(e):
        rem=low-s[n-h]-(s[n+i]-s[n])
        cap.append(min(T,(e-i)*L//max(1,rem)))
    X=prod(cap)
    room=s[n+e]-low
    hh=0
    nodes=[0]*(h+1)
    def cover(end,m,room,D,A):
        if s[end]-s[end-m]>room:return True
        H=prod(q[end-m:end])
        nodes[h-m]+=1
        z=H*X
        for i in range(j):
            E=gap(A,5*D,z)
            if E==0:break
            z=z*((j-i+1)*5*D*z//E)
        else:
            if gap(A,5*D,z)>36*H*H:return True
        if not m:
            print('issue',j,h,m,nodes,flush=True)
            return False
        for i in range(end-1,m-2,-1):
            if s[i+1]-s[i+1-m]>room:break
            v=q[i]
            if not cover(i,m-1,room-L//v,D//v,(A+5*(D//v))//v):return False
        return True
    print(k,j,h,cover(n,h,room,M,6*M-5*sum(M//v for v in q[:n])),nodes,flush=True)
for k in [206,208]:
 for j in range(k-n,-1,-1):
  for h in range(35):sweep(k,j,h)
