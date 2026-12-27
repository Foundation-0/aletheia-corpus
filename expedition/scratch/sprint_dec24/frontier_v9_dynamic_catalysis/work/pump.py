# second-order pumping theory at equilibrium reference, 3-cycle, exact symbolic
import sympy as sp
a,b=sp.symbols('alpha b',real=True); K1,K2,K3,p0,p1,p2=sp.symbols('K1 K2 K3 p0 p1 p2',positive=True)
L=sp.Matrix([[K1+K3,-K1,-K3],[-K1,K1+K2,-K2],[-K3,-K2,K2+K3]]); Pi=sp.diag(1/p0,1/p1,1/p2)
g=sp.Matrix([0,1,a]); s=[1,a-1,-a]
# q_i = beta_{i+1}s_{i+1}+(1-beta_i)s_i , uniform beta=1/2+b, step i enters state i (i=1,2), step3 enters state 0
be=sp.Rational(1,2)+b
q=sp.Matrix([be*s[0]+(1-be)*s[2], be*s[1]+(1-be)*s[0], be*s[2]+(1-be)*s[1]])
M=Pi*L
Qinf=sp.factor(sp.expand((q.T*M*M*g)[0]))
Q0b=sp.factor(sp.expand((q.T*M*M*g)[0].subs(b,0)))
print('Qinf(b=0)=',Q0b)
print('sum s^2 b =',sp.factor(b*sum(x**2 for x in s)))
eq={p0:sp.Rational(1,3),p1:sp.Rational(1,3),p2:sp.Rational(1,3)}
print('uniform p, b=0:',sp.factor(Q0b.subs(eq)))
print('uniform p:',sp.factor(sp.collect(sp.expand(Qinf.subs(eq)),b)))
