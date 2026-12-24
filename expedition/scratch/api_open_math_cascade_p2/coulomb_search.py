"""Solve two equilibrium equations at a trial point. Only exact enclosures admit hits."""
from math import isqrt
from random import Random
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from oracle_filter_p2 import sites,F,PASS

def solve(a,b,h,H,x,y):
    def inv(r):return isqrt((1<<160)//r**3)
    def pair(w,z):
        u,v=w-x,-w-x
        r,s=inv(u*u+z*z),inv(v*v+z*z)
        return u*r+v*s,z*(r+s)
    A,B=pair(a,h-y)
    C,D=pair(b,-y)
    T=inv(x*x+(H-y)**2)
    p=(C*(H-y)+D*x)*T
    q=(-x*B-(H-y)*A)*T
    t=A*D-B*C
    if p*q<=0 or p*t<=0:return
    if p<0:p,q,t=-p,-q,-t
    X=Y=Z=0
    for u,v,w in [(b,0,q),(a,h,p),(0,H,t),(-a,h,p),(-b,0,q)]:
        u-=x;v-=y
        g=isqrt((1<<200)//(u*u+v*v)**5)*w
        X+=g*(2*u*u-v*v)
        Y+=g*(2*v*v-u*u)
        Z+=g*3*u*v
    if X<=0 or X*Y<=Z*Z:return
    neg=False
    for i in range(1,100):
        z=H*i
        l=h*100-z
        m=H*100-z
        U=10000*a*a+l*l
        V=10000*b*b+z*z
        force=2*p*l*inv(U)-2*q*z*inv(V)+t*((1<<80)//m**2)
        if force>=0 and neg:
            if 2*p*(20000*a*a-l*l)*inv(U)//U+2*q*(20000*b*b-z*z)*inv(V)//V>t*((1<<80)//m**3):
                for scale in [1,2,5,10,100,1000,10000,1000000]:
                    Q,W=round(F(scale*q,p)),round(F(scale*t,p))
                    if min(Q,W)<=0:continue
                    d=[1,5,b,0,Q,a,h,scale,0,H,W,-a,h,scale,-b,0,Q,x,y,-x,y,0,str(z)+'/100']
                    if sites(list(map(F,d)))[0]==PASS:return d
        neg=force<0

if __name__=='__main__':
    rng=Random(2357)
    for k in range(2000000):
        a=rng.randrange(5,151)
        b=rng.randrange(20,151)
        H=rng.randrange(20,351)
        h=rng.randrange(H//2,H)
        if a*H<=b*(H-h):continue
        x,y=rng.randrange(1,max(a,b)),rng.randrange(1,H)
        d=solve(a,b,h,H,x,y)
        if d:
            print(k,d,sites(list(map(F,d))),flush=True)
            break
    else:print('No certified triple in this search')
