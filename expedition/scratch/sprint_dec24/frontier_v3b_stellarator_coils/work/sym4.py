import sympy as sp, pickle, time
t0=time.time()
l,th=sp.symbols('l theta',real=True); i,eta=sp.symbols('iota eta',positive=True); b2c,b2s=sp.symbols('b2c b2s',real=True)
F=lambda n: sp.Function(n)(l); k,tau,s,X20,Y20=[F(n) for n in 'kappa tau sigma X20 Y20'.split()]
eA,eB,b20,*_=pickle.load(open('sym3.pkl','rb'))
d,k1,t1,s1,x0,x1,y1,i2=sp.symbols('delta k1 t1 s1 x0 x1 y1 i2'); N=sp.symbols('N',positive=True,integer=True)
g=eta**2
s1v=-2*g*t1/N; i2v=g*k1*t1*(2*N**2-1)/((N**2-1)*(1+g**2))
x1v=k1*(g/(1+g**2)+N**2*(1-g**2)/(4*g)-x0)
y1v=sp.solve(N**3*g**2*s1-N**3*s1-N*g**2*s1-8*N*g**2*y1+8*N*g*s1*x0+2*g**3*t1,y1)[0].subs(s1,s1v)
ka2,ta2,sg2,xa2,ya2=[sp.Function(n)(l) for n in ('ka2','ta2','sg2','xa2','ya2')]
sub={k:1+d*k1*sp.cos(N*l)+d**2*ka2,tau:d*t1*sp.cos(N*l)+d**2*ta2,s:d*s1v*sp.sin(N*l)+d**2*sg2,X20:x0+d*x1v*sp.cos(N*l)+d**2*xa2,Y20:d*y1v*sp.sin(N*l)+d**2*ya2}
def second(e):
    e=e.subs(b2s,0).subs(sub).doit().subs(i,d**2*i2v)
    return sp.expand(sp.diff(e,d,2).subs(d,0)/2)
A2=second(eA)
# average over period: drop second-order functions' derivatives (means of derivatives vanish); keep undifferentiated ones
c_,s_=sp.symbols('c_ s_')
def avg(e):
    e=sp.expand(sp.expand(e).subs({sp.cos(N*l):c_,sp.sin(N*l):s_})); return sp.simplify(e.coeff(c_,0).coeff(s_,0)+(e.coeff(c_,2).coeff(s_,0)+e.coeff(s_,2).coeff(c_,0))/2)
terms=sp.Add.make_args(A2); lin=[]; quad=[]
for t in terms: (lin if t.has(ka2,ta2,sg2,xa2,ya2) else quad).append(t)
print('linear 2nd-order terms:',sp.simplify(sp.Add(*lin)))
q2=avg(sp.Add(*quad))+g/2*(-k1*t1/(2*(N**2-1))); print('mean quad:',sp.factor(q2)); print(time.time()-t0)
print('x0 =',[sp.factor(z) for z in sp.solve(q2,x0)])
