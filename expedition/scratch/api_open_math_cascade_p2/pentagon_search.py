"""Integer search. Impose an off-axis equilibrium exactly by a cross product."""
from math import gcd
from random import Random

def solve(a,b,h,H,x,y):
    def pair(w,z):
        u,v=w-x,-w-x
        r,s=u*u+z*z,v*v+z*z
        return (u*s*s+v*r*r,z*(r*r+s*s),r*r*s*s)
    A,B,R=pair(a,h-y)
    C,D,S=pair(b,-y)
    T=(x*x+(H-y)**2)**2
    p=(C*(H-y)+D*x)*R
    q=(-x*B-(H-y)*A)*S
    t=(A*D-B*C)*T
    if p*q<=0 or p*t<=0:return
    d=gcd(p,q,t)*(1 if p>0 else -1)
    p,q,t=p//d,q//d,t//d
    P=[(b,0,q),(a,h,p),(0,H,t),(-a,h,p),(-b,0,q)]
    X=Y=Z=0
    den=1
    for u,v,w in P:
        u-=x;v-=y
        g=(u*u+v*v)**3
        X=X*g+w*den*(3*u*u-v*v)
        Y=Y*g+w*den*(3*v*v-u*u)
        Z=Z*g+w*den*4*u*v
        den*=g
    if X<=0 or X*Y<=Z*Z:return
    # Search for axial sign changes. Every hit still needs exact certification.
    neg=False
    for i in range(1,100):
        z=H*i
        l=h*100-z
        m=H*100-z
        U=10000*a*a+l*l
        V=10000*b*b+z*z
        force=2*p*l*V**2*m**3-2*q*z*U**2*m**3+t*U**2*V**2
        if force>=0 and neg:
            if 2*p*(30000*a*a-l*l)*V**3*m**4+2*q*(30000*b*b-z*z)*U**3*m**4>t*U**3*V**3:
                return [2,5]+[e for site in P for e in site]+[x,y,-x,y,0,str(z)+'/100']
        neg=force<0

if __name__=='__main__':
    from pathlib import Path
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from oracle_filter_p2 import sites,F,PASS
    rng=Random(27195)
    for k in range(800000):
        H=rng.randrange(20,401)
        h=rng.randrange(1,H)
        a,b=rng.randrange(2,201),rng.randrange(2,201)
        if a*H<=b*(H-h):continue
        x,y=rng.randrange(1,max(a,b)),rng.randrange(1,H)
        result=solve(a,b,h,H,x,y)
        if result:
            status,details=sites(list(map(F,result)))
            if status==PASS:
                print(k,result,details)
                break
    else:print('No certified triple in this search')
