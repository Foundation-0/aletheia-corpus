from math import sqrt
def cond(x,F,k,lam):
    q=2*sqrt(F); de=(4*F+4*k*x)/(1+4*k)
    V1=q*q/4+x*(.5-x-q)+lam*((1-x-q)*(x-q*q)-x*x)
    s=.5-2*x-q+lam*(-(x-q*q)+(1-x-q)*(1+4*k)-2*x)
    if 1-q-de<=de: return (V1,-1)
    II=.25-1.5*de+(2-lam)*de*de+s*(x-de)
    return V1,II
def lamrange(x,F,k):
    ok=[l/400 for l in range(0,101) if max(cond(x,F,k,l/400))<=1e-12]
    return (min(ok),max(ok)) if ok else None
def test(B,x1,verbose=0):
    A=1/49-B*(x1-2/7)**2
    allg=True
    for i in range(0,101):
        x=2/7+(.5-2/7)*(i/100)**2
        g=A+(B*(x1-x)**2 if x<x1 else 0); k=2*B*(x1-x) if x<x1 else 0
        lo=0;hi=.25
        for j in range(0,21):
            F=g+(x/4-g)*(j/20)**2
            r=lamrange(x,F,k)
            if r is None:
                if verbose: print('fail',x,F,k); 
                return False
            if j==0: r0=r
            lo=max(lo,r[0]);hi=min(hi,r[1])
        if verbose and i%5==0: print('%.4f g=%.6f k=%.4f lam@g %s common [%.4f,%.4f]'%(x,g,k,r0,lo,hi))
        if lo>hi: 
            if verbose: print('nocommon',x)
            allg=False
    return allg
if __name__=="__main__":
    for x1 in [.31,.315,.32,.325,.33,.335,.34,.35]:
        good=[]
        for kk in [.332,.336,.34,.344,.348,.352,.356]:
            if test(kk/2/(x1-2/7),x1): good.append(kk)
        print(x1,good)
