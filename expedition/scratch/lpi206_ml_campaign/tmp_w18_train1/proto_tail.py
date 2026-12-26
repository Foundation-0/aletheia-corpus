import math
def pdf(z): return math.exp(-0.5*z*z)/math.sqrt(2*math.pi)
def relu2(z): return max(z,0.0)**2
def silu(z): return z/(1.0+math.exp(-z))
def swig(z): return silu(z)*z
def quad(f, lo=-12.0, hi=12.0, n=240000):
    h=(hi-lo)/n; s=f(lo)+f(hi)
    for i in range(1,n):
        z=lo+i*h
        s += (4 if i%2 else 2)*f(z)
    return s*h/3
for name,f in [('relu2',relu2),('silu',silu),('swiglu_pair',swig)]:
    m1=quad(lambda z: f(z)*pdf(z)); m2=quad(lambda z: f(z)**2*pdf(z)); m4=quad(lambda z: f(z)**4*pdf(z))
    print(name, 'm1',m1,'m2',m2,'m4',m4,'kurt',m4/(m2*m2))
# clipping threshold at tail prob 1%
def tail_prob(f,tau): return quad(lambda z: pdf(z)*(1.0 if abs(f(z))>tau else 0.0))
for name,f in [('relu2',relu2),('silu',silu),('swiglu_pair',swig)]:
    lo,hi=0.0,50.0
    for _ in range(60):
        mid=(lo+hi)/2
        if tail_prob(f,mid)>0.01: lo=mid
        else: hi=mid
    tau=(lo+hi)/2
    m2=quad(lambda z: f(z)**2*pdf(z)); cl=quad(lambda z: f(z)**2*pdf(z)*(1.0 if abs(f(z))>tau else 0.0))
    print(name,'tau99',tau,'clipped_energy_frac',cl/m2)
