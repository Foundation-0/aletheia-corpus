from math import sqrt
import sys
LM=.25
def val(x,F,k,lam):
    # returns max_d V1(d)-s0(d-x), s0 the largest slope permitted by (II) ; want <0
    q=2*sqrt(F); de=(4*F+4*k*x)/(1+4*k)
    if 1-q-de<=de: return -1,0
    s=-(.25-1.5*de+(2-lam)*de*de)/(x-de)
    # V1(d)= q^2/4+ d(1/2-d-q)+lam*((1-d-q)(d(1+4k)-q^2-4kx)-d^2)
    e=1+4*k;w=q*q+4*k*x
    A=-1-lam*(e+1); B=.5-q+lam*((1-q)*e+w)-s; C=q*q/4-lam*(1-q)*w+s*x
    # tangent slope (max over allowed s<=s0): optimal s = tangent if tangent<=s0
    t=2*A*x+B  # derivative of V1-s0(d-x) at x
    if t<=0: C+=t*x; B-=t; s+=t   # decrease s? s'=s+t gives tangency
    return C-B*B/(4*A),s
def best(x,F,k):
    N=40;ls=[LM*(i/N)**2 for i in range(N+1)]
    v=[val(x,F,k,l)[0] for l in ls];i=min(range(N+1),key=lambda j:v[j])
    a,c=ls[max(0,i-1)],ls[min(N,i+1)]
    for _ in range(30):
        p,q=a+(c-a)/3,c-(c-a)/3
        if val(x,F,k,p)[0]<val(x,F,k,q)[0]:c=q
        else:a=p
    l=(a+c)/2;w=val(x,F,k,l)[0]
    return (w,l) if w<v[i] else (v[i],ls[i])
def allok(x,F,k): return all(best(x,F+(x/4-F)*(j/10)**2,k)[0]<=1e-11 for j in range(11))
def kmin(x,F):
    if allok(x,F,0): return 0
    for j in range(1,41):
        if allok(x,F,j*.02):
            a,b=(j-1)*.02,j*.02
            for _ in range(14):
                c=(a+b)/2
                if allok(x,F,c): b=c
                else:a=c
            return b
    return None
if __name__=="__main__":
    for LM in (.25,):
        x=2/7;F=1/49+1e-9;h=.0005;i=0
        while x<.5:
            k=kmin(x,F); g=(x-sqrt(2*x*x-x/2))**2
            if i%6==0 or k is None: print('%.4f g=%.6f gamma=%.6f k=%s best=%s'%(x,F,g,k,best(x,F,k) if k is not None else None),flush=True)
            if k is None or (k==0 and x>.33): break
            F-=k*h;x+=h;i+=1
        for x in [.2857142858,.29,.295,.30,.305,.31,.315,.32,.33,.34,.36,.4,.45,.5]:
            a,b=0,x/4
            for _ in range(24):
                c=(a+b)/2
                if allok(x,c,0): b=c
                else:a=c
            print('F0 %.4f %.6f'%(x,b),best(x,b,0))
