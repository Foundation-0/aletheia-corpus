import sys; sys.path.insert(0,'explore')
from eng import *
from ii1 import run, mat_mul
T=6; q=2
M=run(q,T+2,1)
k=var('k'); eta=var('eta')
# substitute a1 = -k*eta^2
def sub(s):
    return S({p:psubs(c,'a1',psc(pmul(k,pmul(eta,eta)),-1)) for p,c in s.d.items()},s.T)
M=[[sub(x) for x in row] for row in M]
one=S({0:const(1)},T)
h0=S({1:eta},T); h1=h0*binom_series(Fr(-1,2),2,T)
inv_h1=S({-1:var('eta',-1)},T)*binom_series(Fr(1,2),2,T+1)
Sm=[[M[0][0], M[0][1]*h0],[M[1][0]*inv_h1, M[1][1]*h0*inv_h1]]
c = const(Fr(1,2)); c=padd(c,pmul(var('b1'),var('k',-1))); c=padd(c,pmul(pmul(eta,eta),var('k',-1)))
kp0=S({1:psc(pmul(c,var('eta',-1)),Fr(-1,4))},T)
kp1=kp0*binom_series(Fr(1,2),2,T)   # eps(n+1)=eps(1+eps^2)^(-1/2); kappa' ~ eps -> times (1+eps^2)^(-1/2)?? fixed below
# kappa'(n) = -c/(4 n h(n)) = -c eps/(4 eta) ; at n+1: -c eps1/(4eta), eps1=eps(1+eps^2)^(-1/2)
kp1=kp0*binom_series(Fr(-1,2),2,T)
Kp1=[[one,kp1],[kp1,one]]
det=one-kp0*kp0
# inverse of det via series 1/(1-x)=1+x+x^2...
x=kp0*kp0; inv=one; pw=one
for _ in range(4): pw=pw*x; inv=inv+pw
Ki0=[[inv,-(kp0*inv)],[-(kp0*inv),inv]]
Z=mat_mul(Kp1,mat_mul(Sm,Ki0))
for i in range(2):
    for j in range(2): print(i,j,Z[i][j])
print("c/2 =",pstr(psc(c,Fr(1,2))))
