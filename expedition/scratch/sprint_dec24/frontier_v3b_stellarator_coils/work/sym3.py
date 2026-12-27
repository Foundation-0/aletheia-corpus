import sympy as sp, time, pickle
from sympy.simplify.fu import TR8
t0=time.time()
l,th=sp.symbols('l theta',real=True); i,eta=sp.symbols('iota eta',positive=True); b2c,b2s=sp.symbols('b2c b2s',real=True)
F=lambda n: sp.Function(n)(l)
k,tau,s,X20,Y20=[F(n) for n in 'kappa tau sigma X20 Y20'.split()]
A,B_,C_,E_=sp.symbols('A B C E')
c,S=sp.cos(th),sp.sin(th); D=lambda a: sp.diff(a,l)+i*sp.diff(a,th); T=lambda a: sp.diff(a,th)
def H(e):
    e=sp.expand(TR8(sp.expand(e))); o={}
    o['0']=e.subs([(sp.cos(n*th),0) for n in (4,3,2,1)]+[(sp.sin(n*th),0) for n in (4,3,2,1)])
    for n in (1,2,3,4): o['c%d'%n]=e.coeff(sp.cos(n*th)); o['s%d'%n]=e.coeff(sp.sin(n*th))
    return o
X1=eta/k*c; Y1=k/eta*(S+s*c); q=eta**2/k**2
Tn=D(X1)-tau*Y1; Tb=D(Y1)+tau*X1; Z2=-(X1*Tn+Y1*Tb)/2
rest=H(-D(Z2)+k**2*X1**2-(Tn**2+Tb**2)/2)            # B2/B0 = kappa X2 + rest
X2c=(b2c-rest['c2'])/k; X2s=(b2s-rest['s2'])/k; b20=k*X20+rest['0']
X2=X20+X2c*sp.cos(2*th)+X2s*sp.sin(2*th)
y2c,y2s=sp.symbols('y2c y2s'); Y2_=Y20+y2c*sp.cos(2*th)+y2s*sp.sin(2*th)
E2t=H(X1*T(Y2_)-Y1*T(X2)+2*(X2*T(Y1)-Y2_*T(X1))+k*X1)
ys=sp.solve([E2t['c1'],E2t['s1']],[y2c,y2s],dict=True)[0]
Y2=Y20+ys[y2c]*sp.cos(2*th)+ys[y2s]*sp.sin(2*th)
E3n=H(2*(Y2*T(Z2)-Z2*T(Y2))-(D(X2)-tau*Y2+k*Z2)); E3b=H(2*(Z2*T(X2)-X2*T(Z2))-(D(Y2)+tau*X2))
eA=E3b['0']+E3b['c2']-s*E3b['s2']-q*E3n['s2']; eB=E3b['s2']+s*(E3b['c2']-E3b['0'])+q*(E3n['c2']-E3n['0'])
print('built',time.time()-t0, sp.count_ops(eA),sp.count_ops(eB))
pickle.dump((eA,eB,b20,X2c,X2s,ys[y2c],ys[y2s]),open('sym3.pkl','wb'))
# circle
d,N,k1,t1,s1,x0,x1,y1,i2=sp.symbols('delta N k1 t1 s1 x0 x1 y1 i2')
sub={k:1+d*k1*sp.cos(N*l),tau:d*t1*sp.cos(N*l),s:d*s1*sp.sin(N*l),X20:x0+d*x1*sp.cos(N*l),Y20:d*y1*sp.sin(N*l)}
def P(e): 
    e=e.subs(b2s,0).subs(sub).doit().subs(i,d**2*i2); return e
def ser(e,n): return sp.simplify(sp.diff(e,d,n).subs(d,0)/sp.factorial(n))
A0,B0=ser(P(eA),0),ser(P(eB),0); A1,B1=ser(P(eA),1),ser(P(eB),1)
print('order0',sp.factor(A0),'|',sp.factor(B0)); sx0=sp.solve([a for a in (A0,B0) if a!=0],x0,dict=True); print(sx0)
b0=sp.simplify(ser(P(b20),0)); b1=sp.simplify(ser(P(b20),1)); print('B20_0',b0,'B20_1',b1)
print('A1',sp.factor(A1)); print('B1',sp.factor(B1)); print(time.time()-t0)
pickle.dump((A0,B0,A1,B1,b0,b1),open('sym3b.pkl','wb'))
