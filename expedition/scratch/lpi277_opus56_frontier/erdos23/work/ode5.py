from math import sqrt
def cond(x,F,k,lam):
    q=2*sqrt(F); de=(4*F+4*k*x)/(1+4*k)
    V1=q*q/4+x*(.5-x-q)+lam*((1-x-q)*(x-q*q)-x*x)
    s=.5-2*x-q+lam*(-(x-q*q)+(1-x-q)*(1+4*k)-2*x)
    top=1-q-de
    if top<=de: return V1
    # h(d)=al d^2+be d+c
    al=.25-lam; be=-(1-de)/2+de-.5+lam*de*(1+4*k)-s; c=(1-de)**2/4+lam*de*(-4*F-4*k*x)+s*x
    h=lambda d:al*d*d+be*d+c
    m=max(h(de),h(top))
    if al<0:
        v=-be/(2*al)
        if de<v<top:m=max(m,h(v))
    return max(V1,m)
def best(x,F,k):
    b=(9,0)
    N=60
    lams=[3*(i/N)**2 for i in range(N+1)]
    v=[cond(x,F,k,l) for l in lams]
    i=min(range(N+1),key=lambda i:v[i])
    a,c=lams[max(0,i-1)],lams[min(N,i+1)]
    for _ in range(40):
        p,q=a+(c-a)/3,c-(c-a)/3
        if cond(x,F,k,p)<cond(x,F,k,q): c=q
        else:a=p
    l=(a+c)/2;w=cond(x,F,k,l)
    if v[i]<=w:return v[i],lams[i]
    return w,l
def allok(x,F,k): return all(best(x,F+(x/4-F)*(j/10)**2,k)[0]<=1e-10 for j in range(11))
def kmin(x,F):
    if allok(x,F,0): return 0
    if not allok(x,F,3): return None
    a,b=0,3
    for _ in range(18):
        c=(a+b)/2
        if allok(x,F,c): b=c
        else: a=c
    return b
if __name__=="__main__":
    x=2/7;F=1/49+1e-9;h=.0005;i=0
    while x<.5:
        k=kmin(x,F); g=(x-sqrt(2*x*x-x/2))**2
        if i%8==0 or k is None: print('%.4f g=%.6f gamma=%.6f k=%s best=%s'%(x,F,g,k,best(x,F,k) if k is not None else None),flush=True)
        if k is None or (k==0 and x>.33): break
        F-=k*h;x+=h;i+=1
    for x in [.2857142858,.29,.295,.30,.305,.31,.315,.32,.33,.34,.36,.4,.45,.5]:
        a,b=0,x/4
        for _ in range(24):
            c=(a+b)/2
            if allok(x,c,0): b=c
            else:a=c
        print('F0',x,b,best(x,b,0),best(x,1/49,0),best(x,x/4,0))
