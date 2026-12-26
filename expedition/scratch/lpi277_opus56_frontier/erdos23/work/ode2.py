from math import sqrt
import sys
def sup_ok(x,F,k,lam,nd=50,tol=1e-12):
    # pointwise: G(d,a)= (1-d-a)^2/4 + d a - d/2 + lam*(a*(d-4F-4k(x-d)) - d^2) ; need concave envelope at x <0: exists slope s
    de=(4*F+4*k*x)/(1+4*k); q=2*sqrt(F)
    pts=[]
    top=1-q-de
    if top<=de: return True
    L=-1e18;U=1e18; mid=None
    for l in range(-1,nd+1):
        d=x if l<0 else de+(top-de)*l/nd
        best=-1e9
        for a in (de,1-d-q):
            if a<de-1e-15: continue
            v=(1-d-a)**2/4+d*a-d/2+lam*(a*(d-4*F-4*k*(x-d))-d*d)
            best=max(best,v)
        if l<0:
            if best>tol: return False
            continue
        # need best <= s (d-x)
        if abs(d-x)<1e-9: 
            if best>tol: return False
            continue
        r=(best-tol)/(d-x)
        if d>x: L=max(L,r)
        else: U=min(U,r)
    return L<=U
lams=[0,.02,.05,.1,.2,.3,.5,.8,1.2,2,3,5]
def allok(x,F,k):
    for j in range(13):
        F1=F+(x/4-F)*(j/12)**2
        if not any(sup_ok(x,F1,k,l) for l in lams): return False
    return True
def kmin(x,F):
    if allok(x,F,0): return 0
    if not allok(x,F,8): return None
    a,b=0,8
    for _ in range(16):
        c=(a+b)/2
        if allok(x,F,c): b=c
        else: a=c
    return b
if __name__=="__main__":
    for x in [.2857142858,.288,.29,.295,.3,.305,.31,.32,.33,.34,.35,.36]:
        g=(x-sqrt(2*x*x-x/2))**2; s=sqrt(2*x*x-x/2); gk=-2*(x-s)*(1-(4*x-.5)/(2*s))
        a,b=g,.0625
        for _ in range(18):
            c=(a+b)/2
            if allok(x,c,0): b=c
            else: a=c
        print(x,'gamma %.6f gk %.4f'%(g,gk),'kmin@gamma',kmin(x,g+1e-7),'F0 %.6f'%b, 'kmin@.0204',kmin(x,1/49))
