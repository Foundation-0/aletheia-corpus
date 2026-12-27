import sympy as sp, time
t0=time.time()
l,th=sp.symbols('l theta',real=True); i,eta=sp.symbols('iota eta',positive=True)
k,tau,s=[sp.Function(n)(l) for n in ('kappa','tau','sigma')]
c,S=sp.cos(th),sp.sin(th)
f=lambda n: sp.Function(n)(l)
X20,X2c,X2s,Y20,Y2c,Y2s,Z20,Z2c,Z2s,Z31c,Z31s,Z33c,Z33s=[f(n) for n in 'X20 X2c X2s Y20 Y2c Y2s Z20 Z2c Z2s Z31c Z31s Z33c Z33s'.split()]
X1=eta/k*c; Y1=k/eta*(S+s*c)
X2=X20+X2c*sp.cos(2*th)+X2s*sp.sin(2*th); Y2=Y20+Y2c*sp.cos(2*th)+Y2s*sp.sin(2*th); Z2=Z20+Z2c*sp.cos(2*th)+Z2s*sp.sin(2*th)
Z3=Z31c*c+Z31s*S+Z33c*sp.cos(3*th)+Z33s*sp.sin(3*th)
D=lambda a: sp.diff(a,l)+i*sp.diff(a,th); T=lambda a: sp.diff(a,th)
def harm(e,ms):
    """Fourier components in theta of trig polynomial"""
    e=sp.expand(sp.expand(e).rewrite(sp.exp)); z=sp.symbols('z'); e=sp.expand(e.subs(th,sp.log(z)/sp.I)); e=sp.expand(sp.powsimp(sp.simplify(e)))
    return e
def comp(e):
    # use product expansion -> collect in cos(n th), sin(n th)
    from sympy.simplify.fu import TR8
    e=sp.expand(TR8(sp.expand(e))); out={}
    for n in range(0,5):
        cn=sp.cos(n*th) if n else None
        if n: out[('c',n)]=sp.expand(e.coeff(sp.cos(n*th))); out[('s',n)]=sp.expand(e.coeff(sp.sin(n*th)))
    out[('c',0)]=sp.expand(e.subs([(sp.cos(n*th),0) for n in (4,3,2,1)]+[(sp.sin(n*th),0) for n in (4,3,2,1)]))
    return {k_:v for k_,v in out.items() if v!=0}
# order r1 (t):
print('o1',sp.simplify(X1*T(Y1)-Y1*T(X1)))
# order r^2
E2t=X1*T(Y2)-Y1*T(X2)+2*(X2*T(Y1)-Y2*T(X1))+k*X1
E2n=Y1*T(Z2)-2*Z2*T(Y1)-(D(X1)-tau*Y1)
E2b=-X1*T(Z2)+2*Z2*T(X1)-(D(Y1)+tau*X1)
cn,cb,ct=comp(E2n),comp(E2b),comp(E2t)
eqs=list(cn.values())+list(cb.values()); print(len(eqs),[k_ for k_ in cn],[k_ for k_ in cb])
sol=sp.solve([cb[('c',1)],cb[('s',1)],cn[('c',1)]],[Z20,Z2c,Z2s],dict=True)[0]
sol={a:sp.factor(b) for a,b in sol.items()}; print({str(a):b for a,b in sol.items()})
rem=sp.factor(cn[('s',1)].subs(sol)); print('compat -> Riccati:',rem)
print('t harmonics',list(ct)); 
for a,b in ct.items(): print(a,sp.factor(b))
print(time.time()-t0)
# order r^3, n and b components (Z3 unknown)
E3n=Y1*T(Z3)-3*Z3*T(Y1)+2*(Y2*T(Z2)-Z2*T(Y2))-(D(X2)-tau*Y2+k*Z2)
E3b=-X1*T(Z3)+3*Z3*T(X1)+2*(Z2*T(X2)-X2*T(Z2))-(D(Y2)+tau*X2)
c3n,c3b=comp(E3n),comp(E3b); print('n',list(c3n)); print('b',list(c3b))
Zs=[Z31c,Z31s,Z33c,Z33s]
keys=[('n',a) for a in c3n]+[('b',a) for a in c3b]; ex=[(c3n if a=='n' else c3b)[b] for a,b in keys]
M=sp.Matrix([[sp.diff(e,z) for z in Zs] for e in ex]); print(M)
# left null vectors
N=M.T.nullspace(); print(len(N)); 
for v in N: print([ (keys[j],sp.factor(v[j])) for j in range(len(keys)) if v[j]!=0])
print(time.time()-t0)
