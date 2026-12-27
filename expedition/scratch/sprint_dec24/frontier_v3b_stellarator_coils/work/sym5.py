import sympy as sp, time
t0=time.time()
p,d,R1,Z1=sp.symbols('phi delta R1 Z1',real=True); N=sp.symbols('N',positive=True,integer=True)
R=1+d*R1*sp.cos(N*p); Z=d*Z1*sp.sin(N*p); D=lambda e: sp.diff(e,p)
v1=sp.Matrix([D(R),R,D(Z)]); v2=sp.Matrix([D(v1[0])-v1[1],D(v1[1])+v1[0],D(v1[2])]); v3=sp.Matrix([D(v2[0])-v2[1],D(v2[1])+v2[0],D(v2[2])])
cr=v1.cross(v2); den=cr.dot(cr); num=cr.dot(v3); dl2=v1.dot(v1)
S=lambda e,n: sp.simplify(sp.diff(e,d,n).subs(d,0)/sp.factorial(n))
n1,n2=S(num,1),S(num,2); d0,d1=S(den,0),S(den,1); print('num0',S(num,0),'den0',d0)
t1=sp.factor(n1/d0); tau2=n2/d0-n1*d1/d0**2
k2=[S(den/dl2**3,j) for j in (0,1)]; print('kappa1',sp.factor(k2[1]/2),' tau1',t1)
l1=S(sp.sqrt(dl2),1)
m=sp.simplify(sp.integrate(sp.expand(tau2+t1*l1),(p,0,2*sp.pi))/(2*sp.pi)); print('mean(tau dl)_2 =',sp.factor(m),time.time()-t0)
