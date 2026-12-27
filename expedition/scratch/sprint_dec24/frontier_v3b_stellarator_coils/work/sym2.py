import sympy as sp, time
from sympy.simplify.fu import TR8
t0=time.time()
l,th=sp.symbols('l theta',real=True); i,eta=sp.symbols('iota eta',positive=True); b2c,b2s=sp.symbols('b2c b2s',real=True)
F=lambda n: sp.Function(n)(l)
k,tau,s,X20,X2c,X2s,Y20,Y2c,Y2s=[F(n) for n in 'kappa tau sigma X20 X2c X2s Y20 Y2c Y2s'.split()]
c,S=sp.cos(th),sp.sin(th); D=lambda a: sp.diff(a,l)+i*sp.diff(a,th); T=lambda a: sp.diff(a,th)
X1=eta/k*c; Y1=k/eta*(S+s*c); q=eta**2/k**2
Z20=(D(X1**2+Y1**2)/4)   # check: Z2 = -(1/4) D(X1^2+Y1^2)?
def H(e):
    e=sp.expand(TR8(sp.expand(e))); o={}
    z=[(sp.cos(n*th),0) for n in (4,3,2,1)]+[(sp.sin(n*th),0) for n in (4,3,2,1)]
    o['0']=e.subs(z); 
    for n in (1,2,3): o['c%d'%n]=e.coeff(sp.cos(n*th)); o['s%d'%n]=e.coeff(sp.sin(n*th))
    return o
ricc={sp.diff(s,l): -i*(1+s**2+q**2)-2*q*tau}
for sg in (1,-1):
    Z2=sg*sp.Rational(1,2)*(X1*D(X1)-X1*tau*Y1+Y1*D(Y1)+Y1*tau*X1)
    En=Y1*T(Z2)-2*Z2*T(Y1)-(D(X1)-tau*Y1); Eb=-X1*T(Z2)+2*Z2*T(X1)-(D(Y1)+tau*X1)
    print(sg,[sp.simplify(sp.expand(TR8(sp.expand(e))).subs(ricc)) for e in (En,Eb)])
