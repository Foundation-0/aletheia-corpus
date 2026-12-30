# untrusted: E1 exact orbit preview with Fractions
from fractions import Fraction as Fr
def P(n): return Fr(2-n,3*n+3)
def Q(n): return Fr(2*n-53,54*n+27)
def orbit(init,N):
    f=list(map(Fr,init))
    for n in range(N): f.append(f[n+2]+P(n)*f[n+1]+Q(n)*f[n])
    return f
import time
t=time.time()
for init in [(1,1,1),(1,0,0),(0,1,0),(0,0,1),(1,2,3)]:
    f=orbit(init,300)
    sc=[n for n in range(1,len(f)) if (f[n]>0)!=(f[n-1]>0)]
    print(init,len(sc),sc[:6],sc[-3:])
print(time.time()-t)
