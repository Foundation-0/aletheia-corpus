"""chi^2 of all measured numbers for a given set of numbers put in; prints the table of the article."""
from model import *; import data as D
def predict(r,v=VF,K=None,**kw):
    z=scales(r,v,**kw); F=families(r,K=K,k=z['k'],shQ=z['shQ'],shT=z['shT']); ex=extra(z); L=math.log10(z['vR']); y,C=RN.withcov(L,**ex); _,o=RN.measured(L,True,**ex); u=upq(r)
    m=np.array([.5,F['mq'][2],F['ml'][2],u[1],F['mq'][1],F['ml'][1],u[0],F['mq'][0],F['ml'][0]])*(v/VF)**0
    V=mixing(F['Uq']); w,p,mbb,sw,Q=neutrinos(F,u,(z['f1'],z['f2'],z['f3']),z['vR'],v,o['fK'])
    # Higgs: lambda(vR) from the top and the right-handed vectors (parity), Hall-Harigaya ; derivative of lambda(vR) with m_H and M_t from own running
    g2=4*PI/RN_inv(o)[1]; gp=4*PI/RN_inv(o)[0]; yt=m[0]; th=-3/(8*PI**2)*yt**4*math.log(math.e/yt)+3/(128*PI**2)*(g2+gp)**2*math.log(math.e*math.sqrt(2)/math.sqrt(g2+gp))+3/(64*PI**2)*g2**2*math.log(math.e*math.sqrt(2)/math.sqrt(g2))
    Mt=brentq(lambda q:RN.measured(L,Mt=q,**ex)[0]/m[0]-1,165,182,xtol=1e-4); mH=brentq(lambda h:RN.measured(L,True,Mt=Mt,mH=h,**ex)[1]['lam']/2-th,100,150,xtol=1e-3)
    return dict(z=z,F=F,y=y,C=C,o=o,m=m,V=(V[0],V[1]/o['fV'],V[2]/o['fV'],V[3],V[4]/o['fV']**2),w=w,p=p,mbb=mbb,sw=sw,Q=Q,lamth=th,Mt=Mt,mH=mH,L=L)
def RN_inv(o): g=o['g']; return 4*PI/(g[0]**2*.6),4*PI/g[1]**2,4*PI/g[2]**2
def asym(x,c,up,dn): return (x-c)/(up if x>c else dn)
def s23pull(x):        # cubic through 1 and 3 sigma of NuFIT 7.0
    c,u,d=D.NU['s23']; lim=D.S23_3s; t=abs(x-c); s,l=(u,lim[1]-c) if x>c else (d,c-lim[0])
    return math.copysign(np.interp(t,[0,s,l,2*l],[0,1,3,6]),x-c)
def chi2(P,show=False,rho=True,loops=True):
    T=[]; a=P['z']['inv']; 
    for n,x,m in zip(('1/alpha_Y','1/alpha_2','1/alpha_3'),a,MEASF): T.append((n,x,m,(x-m)/math.hypot(D.TH['inv'],.07 if n[-1]=='3' else .01)))
    T.append(('m_H',P['mH'],D.MH[0],(P['mH']-D.MH[0])/math.hypot(D.TH['mH'],D.MH[1])))
    d=np.log(P['m']/P['y']); C=P['C']+np.diag([D.TH['mass']]*9)**2; X9=float(d@np.linalg.solve(C,d)); s=np.sqrt(np.diag(C))
    for n,x,m,q in zip(RN.NM,P['m'],P['y'],d/s): T.append(('m_'+n,x,m,q))
    for n,x in zip(('Vus','Vcb','Vub','gamma'),P['V']): c,e=D.CKM[n]; T.append((n,x,c,(x-c)/e))
    for n,x in zip(('s12','s13'),P['p']): c,e=D.NU[n]; T.append((n,x,c,(x-c)/e))
    T.append(('s23',P['p'][2],D.NU['s23'][0],s23pull(P['p'][2])))
    w=P['w']; dm=np.array([w[1]**2-w[0]**2,w[2]**2-w[0]**2]); c=np.array([D.NU['dm21'][0],D.NU['dm31'][0]]); e=np.array([D.NU['dm21'][1],D.NU['dm31'][1]])/c; R=np.log(dm/c); Cn=np.diag(e**2)+(2*D.TH['nu'])**2*np.ones((2,2)); Xn=float(R@np.linalg.solve(Cn,R))
    for n,x,m,q in zip(('dm21','dm31'),dm,c,R/np.sqrt(np.diag(Cn))): T.append((n,x,m,q))
    X=sum(t[3]**2 for t in T if not t[0].startswith(('m_t','m_b','m_c','m_s','m_mu','m_u','m_d','m_e','dm')) )+X9+Xn
    if show:
        for t in T: print('   %-10s computed %.5g  measured %.5g  ratio %.4f  pull %+.1f'%(t[0],t[1],t[2],t[1]/t[2],t[3]))
        print('   nine masses with correlations %.1f ; two splittings %.1f ; sum of the 22 %.1f ; rho^(1/4) %.3f meV (%.2f)'%(X9,Xn,X,P['z']['rho'],D.RHO[0]))
        print('   M_t %.2f  m_H %.1f  Sum m_nu %.1f meV  m_bb %.2f meV  lambda(vR) %.4f  log vR %.3f'%(P['Mt'],P['mH'],w.sum()*1e3,P['mbb']*1e3,P['lamth'],P['L']))
    return X,T
if __name__=='__main__':
    P=predict(RSTAR); print('ONE number (v); r* = %.5f'%RSTAR); chi2(P,True)
    print('step free:'); 
    for r in(9.74,9.76,9.77,9.78,9.7864,9.79,9.80,9.81,9.83): x=chi2(predict(r))[0]; print('   r %.4f chi2 %.1f  rho %.3f'%(r,x,lengths(r)['rho']))
