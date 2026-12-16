from sympy import symbols, cancel, factor, prod, together
x,m,t,y,z=symbols('x m t y z',positive=True)
D=m*x
h=(-1,(x-1)*m/(4-m),x)
w=[factor((D+h[i-2]*h[i-1])/(h[i]-h[i-2])/(h[i]-h[i-1])) for i in range(3)]
print('w',w)
# angular variance ratio t = (1-tau)/tau = 2d-1
G=[[factor(h[i]*h[j]+t*(D*(int(i==j)/w[i]-1)-h[i]*h[j])) for j in range(3)] for i in range(3)]
g=[G[i][i] for i in range(3)]
print('g',g)
l=[factor(g[i]*w[i]/((t+1)*D)) for i in range(3)]
print('l',l)
L=[factor(g[i-1]+g[i-2]-2*G[i-1][i-2]) for i in range(3)]
print('perp L',L)
sq=[factor(L[i]*g[i]) for i in range(3)]
print('sq',sq)
def jac(u,v,x=x,y=m):
    return u.diff(x)*v.diff(y)-u.diff(y)*v.diff(x)
def W(p,q):
    return p.diff(x)*q-p*q.diff(x)
from sympy import Matrix
N=[a.as_numer_denom() for a in sq]
F=[factor(N[i][0]*N[i-1][1]*N[i-2][1]) for i in range(3)]
from sympy import gcd
gcd3=gcd(gcd(F[0],F[1]),F[2])
F=[factor(f/gcd3) for f in F]
print('F',F,flush=True)
from sympy import Poly
def poly(f):
    return Poly(cancel(f.subs({m:y/(1+y),t:1+z})*(1+y)**6),x,y,z)
F=list(map(poly,F))
def info(f):
    print(f.degree_list(),len(f.terms()), min(f.coeffs()),max(f.coeffs()))
for f in F: info(f)
Jac=sum(F[i]*(F[i-2].diff(x)*F[i-1].diff(y)-F[i-2].diff(y)*F[i-1].diff(x)) for i in range(3))
info(Jac)
for f,e in Jac.factor_list()[1]:
    print(e, str(f.as_expr())[:500])
    info(f)
