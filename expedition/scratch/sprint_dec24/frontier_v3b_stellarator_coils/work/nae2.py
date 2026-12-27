import numpy as np, sympy as sp, pickle
from numpy import pi
from nae1 import nae1
l=sp.symbols('l',real=True)
eA,eB,b20,X2c,X2s,Y2c,Y2s=pickle.load(open('sym3.pkl','rb'))
i,eta=sp.symbols('iota eta',positive=True); b2c,b2s=sp.symbols('b2c b2s',real=True)
fn={n:sp.Function(n)(l) for n in ('kappa','tau','sigma','X20','Y20')}
S={}; sub=[]
for n,mx in (('X20',2),('Y20',2),('sigma',4),('kappa',4),('tau',3)):
    for o in range(mx,-1,-1):
        S[n,o]=sp.Symbol(n+'_%d'%o); sub.append((sp.diff(fn[n],l,o) if o else fn[n],S[n,o]))
rep=lambda e: sp.expand(e.doit().subs(sub))
eA,eB,b20=[rep(e) for e in (eA,eB,b20)]
un=[S['X20',0],S['X20',1],S['Y20',0],S['Y20',1]]
args=[S[n,o] for n,mx in (('sigma',4),('kappa',4),('tau',3)) for o in range(mx+1)]+[i,eta,b2c,b2s]
z={u:0 for u in un}
co=[[sp.diff(e,u) for u in un]+[e.subs(z)] for e in (eA,eB)]; assert all(sp.simplify(sp.diff(c,u))==0 for r in co for c in r[:4] for u in un)
f=sp.lambdify(args,[co[0],co[1],b20.subs(z)],'numpy',cse=True)
def nae2(rc,zs,nfp,eta_,b2c_,n=61):
    a=nae1(rc,zs,nfp,eta_,n); D=np.diag(1/a['dl'])@a['D']; der=lambda v,m: [np.linalg.matrix_power(D,o)@v for o in range(m+1)]
    # smooth high derivatives through uniform-phi spectral D
    il=a['iota']/a['lp']; ar=der(a['sig'],4)+der(a['kap'],4)+der(a['tau'],3)
    cA,cB,b0=f(*ar,il,eta_,b2c_,0.); I=np.ones(n); d=lambda v: np.diag(np.asarray(v)*I)
    M=np.block([[d(c[0])+d(c[1])@D,d(c[2])+d(c[3])@D] for c in (cA,cB)]); rhs=-np.concatenate([cA[4]*I,cB[4]*I])
    s=np.linalg.solve(M,rhs); X20,Y20=s[:n],s[n:]; B20=a['kap']*X20+b0*I
    w=a['dl']/a['dl'].sum(); m=B20@w
    a.update(X20=X20,Y20=Y20,B20=B20,B20mean=m,B20var=B20.max()-B20.min(),B20res=np.sqrt((B20-m)**2@w),d2V=4*pi**2*a['lp']*(3*eta_**2-4*m),
       LgB=1/np.sqrt(a['kap']**2+(a['tau']+il*a['q'])**2+(D@np.log(a['kap'])-il*a['sig'])**2)); return a
if __name__=='__main__':
    P=[('r2 5.1',[1,.155,.0102],[0,.154,.0111],2,.64,-.00322),('r2 5.2',[1,.173,.0168,.00101],[0,.159,.0165,.000985],2,.632,-.158),
    ('2022QA',[1,-0.199449520320017,0.0239839546865877,-0.00267077266433249,0.000263369906075079,-2.28252686940861e-05,1.77481423558342e-06,-1.11886947533483e-07],[0,0.153090987614971,-0.0220380957634702,0.00273207449905532,-0.000289902600946716,2.60032185367434e-05,-1.93900596618347e-06,1.07177057081779e-07],2,-.546960261227405,-.226693190121799),
    ('2022QHn4L',[1,.17,.01804,.001409,5.877e-05],[0,.1581,.01820,.001548,7.772e-05],4,1.569,.1348)]
    for nm,rc,zs,nf,e,b in P:
        a=nae2(rc,zs,nf,e,b); print(nm,'iotaN=%.12f B20mean=%.8f B20var=%.3e res=%.3e d2V=%.5f minLgB=%.4f 1/kmax=%.4f taumax=%.3f'%(a['iota'],a['B20mean'],a['B20var'],a['B20res'],a['d2V'],a['LgB'].min(),1/a['kap'].max(),abs(a['tau']).max()))
    # perturbation theorem
    for N,e,b,R1,Z1 in ((2,.7,.1,.01,.01),(2,.7,.1,.001,.001),(3,1.1,-.3,.001,.0015),(4,.8,.2,.0005,-.001)):
        a=nae2([1,R1],[0,Z1],N,e,b,31); k1=(N*N-1)*R1; t1=-N*(N*N-1)*Z1; g=e*e
        print(N,'iota/theory',a['iota']/(g*k1*t1*(2*N*N-1)/((N*N-1)*(1+g*g))),'B20var/theory',a['B20var']/(2*abs(k1)*g/(1+g*g)),'inv',abs(a['iota'])/(a['B20var']*abs(a['tau']).max()),(2*N*N-1)/2/(N*N-1),'B20mean',a['B20mean'])
