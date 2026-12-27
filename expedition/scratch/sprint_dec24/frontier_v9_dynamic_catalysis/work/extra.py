from sens import *
def obJ(sc,J0,fe=0.):   # max eta at TOF>=J0
    def f(X):
        with np.errstate(all='ignore'):
            J,FE,e,c=sc(X);return -e,np.where(np.isfinite(e)&(e>0),np.maximum(0,np.log(J0/np.maximum(J,1e-12)))+np.maximum(0,fe-FE),9.)
    return f
def obFE(sc,fe,eta):
    def f(X):
        with np.errstate(all='ignore'):
            J,FE,e,c=sc(X);return -np.log(np.maximum(J,1e-12)),np.where(np.isfinite(e),np.maximum(0,eta-e)+np.maximum(0,fe-FE)+(J<1e-9),9.)
    return f
S=lambda X:single(X,O,20.,1);D=lambda X:single(X,O,20.,2)
b1=([-1.5,-1.6],[1.5,.3]);b2=([-1.5]+Ub[0]+[-10]*2+[-10],[1.5]+Ub[1]+[0]*2+[6])
w=sys.argv[1];sh=lambda r:'TOF %.4g FE %.3f eta %.4f cap %.3g'%tuple(float(v[0]) for v in r)
if w=='same':
    for J0 in (4.623,1.53,.4632,.09932,.002073):
        x,_=defeas(obJ(S,J0),*b1,200,400,0,tmax=5);print('static at TOF',J0,sh(S(x[None])),np.round(x,4))
if w=='fe':
    for fe in (.8,.9,.95):
        for eta in (.3,):
            x,_=defeas(obFE(S,fe,eta),*b1,200,400,0,tmax=3);print('FE>=',fe,'stat',sh(S(x[None])),np.round(x,3))
            y,_=defeas(obFE(D,fe,eta),*b2,200,3000,0,x0=[-0.421,0.058,-0.197,-3.826,-4.935,-2.2],tmax=11);print('   pulsed',sh(D(y[None])),np.round(y,3),flush=True)
if w=='co2':
    # CO2-like network: every arrival step carries an electron; equal intrinsic HER handicap
    I2=mk('C')
    for nm,k,s in (('base',[1e2,1e2,1e4,1e3,1e1],(1.3,-.3,.6,.1)),('fastHey',[1e2,1e2,1e4,1e3,1e3],(1.3,-.3,.6,.1)),('Hblock',[1e2,1e2,1e4,1e3,1e1],(1.3,-.3,.6,-.1))):
        o=mk('C');o.lk=np.log(np.array(k,float));o.al,o.de,o.ah,o.dh=s
        for eta in (.5,.7):
            f1=lambda X:single(X,o,20.,1);f2=lambda X:single(X,o,20.,2)
            x,_=defeas(ob(f1,eta),*b1,150,300,0,tmax=2);y,_=defeas(ob(f2,eta),*b2,200,3000,1,x0=np.r_[x[0],x[1],x[1],0,0,-3],tmax=6)
            print('CO2',nm,eta,'stat',sh(f1(x[None])),np.round(x,3),'| pulsed',sh(f2(y[None])),np.round(y,3),flush=True)
