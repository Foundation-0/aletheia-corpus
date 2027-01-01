"""How sharply do the neutrinos test the form of K, what may change it, and do the mixing angles need an error of the steps?  (Secs. 4, 5; found by the session of the beta-decay papers, repeated here)
 1. every entry of K moved at random; the five numbers moved at random inside the form
 2. factors: one for each wave (the vertices Y), one for K as a whole (the loops at v_R give 1.0093, main paper A.73)
 3. the 0.5 % of each mass as a factor of its wave: errors of the angles, and chi^2 of the 22 numbers with all correlations"""
from fit import *
R=9.7892; P=predict(R); Z=P['z']; FK,FV=P['o']['fK'],P['o']['fV']; FN=(Z['f1'],Z['f2'],Z['f3']); K0=Kof(R); k=R**-2/math.sqrt(8); y2=k/math.sqrt(R); Y0=y2*np.array([1/R,1,R]); DQ=np.diag([1.5,.5,R+.5])
def leptons(K,e=np.zeros(3),up=np.zeros(3)):      # ln m_e, m_mu, m_tau ; sin^2 12, 13, 23 ; ln dm21, ln dm31
    Y=Y0*(1+e); N=np.diag(1/Y)@(-y2*K)@np.diag(1/Y); Ci=np.diag([1,1,1/math.sqrt(1-Z['shT'])]); H=np.diag(Y**-2.)+N.T@N; w,U=np.linalg.eigh(Ci@H@Ci); i=np.argsort(-w); m=w[i]**-.5; B=(N@Ci@U[:,i])*m
    w,p,_,_,_=neutrinos(dict(B=B),upq(R)*(1+up),FN,Z['vR'],VF,FK); return np.array([*np.log(m),*p,math.log(w[1]**2-w[0]**2),math.log(w[2]**2-w[0]**2)])
def quarks(e=np.zeros(3)):      # ln m_d, m_s, m_b ; V_us, V_cb, V_ub, gamma
    m,U,_=light(-y2*(DQ+.5j*(nn@K0-K0@nn)),Y0*(1+e)); u,s,_=np.linalg.svd(np.diag([1,1,math.sqrt(1-Z['shQ'])])@U@np.diag(m)); i=np.argsort(s); V=mixing(u[:,i]); return np.array([*np.log(s[i]),V[0],V[1]/FV,V[2]/FV,V[3]])
L0=leptons(K0); rel=lambda a:np.array([a[3]/L0[3]-1,a[4]/L0[4]-1,a[5]/L0[5]-1,math.exp(a[6]-a[7]-L0[6]+L0[7])-1])
def sym(g,e): E=g.normal(size=(3,3)); E=np.triu(E); return 1+e*(E+np.triu(E,1).T)
if __name__=='__main__':
    print('eigenvalues of K',np.round(np.sort(np.linalg.eigvalsh(K0)),3),'largest entry %.2f'%abs(K0).max())
    for e in(.001,.005,.01):
        g=np.random.default_rng(3); A=np.array([rel(leptons(K0*sym(g,e))) for _ in range(4000)]); print('entries of K moved by %.1f %%: medians of the changes, per cent: s12 %.1f s13 %.1f s23 %.1f ratio of splittings %.1f'%(100*e,*(100*np.median(abs(A),axis=0))))
    for e in(.001,.01):
        g=np.random.default_rng(4); A=[]
        for _ in range(4000): q=1+e*g.normal(size=5); A.append(rel(leptons(gram(R,(R+1)*q[0],.5*q[1],2/3*q[2],2/R*q[3],1.5*q[4])-.5*np.eye(3))))
        print('the five numbers moved by %.1f %% inside the form: s12 %.1f s13 %.1f s23 %.1f ratio %.1f'%(100*e,*(100*np.median(abs(np.array(A)),axis=0))))
    g=np.random.default_rng(5); A=np.array([rel(leptons(K0,.01*g.normal(size=3))) for _ in range(4000)]); print('one factor for each wave, 1 %% on the vertices: s12 %.1f s13 %.1f s23 %.1f ratio %.1f (spread)'%tuple(100*A.std(0)))
    for a in(1.0093,1.01): d=rel(leptons(a*K0)); print('K as a whole times %.4f: s12 %+.1f s13 %+.1f s23 %+.1f ratio %+.1f'%(a,*(100*d)))
    # errors of the steps carried from the masses to the angles
    h=1e-5; n=18; G=np.zeros((n,9)); ix={q:i for i,q in enumerate(RN.NM)}; O=np.array([*[0]*9,*quarks()[3:],*L0[3:]])
    for j,q in enumerate(('u','c','t')): e=np.zeros(3); e[j]=h; G[ix[q],j]=1; G[13:,j]=(leptons(K0,up=e)[3:]-L0[3:])/h
    for j in range(3):
        e=np.zeros(3); e[j]=h; l=(leptons(K0,e)-L0)/h; b=(quarks(e)-quarks())/h
        for a,q in enumerate(('e','mu','tau')): G[ix[q],3+j]=l[a]
        for a,q in enumerate(('d','s','b')): G[ix[q],6+j]=b[a]
        G[13:,3+j]=l[3:]; G[9:13,6+j]=b[3:]
    T=G@np.linalg.inv(G[:9]); gK=np.zeros(n); l=(leptons(K0*(1+h))-L0)/h; gK[[ix[q] for q in('e','mu','tau')]]=l[:3]; gK[13:]=l[3:]
    y=np.array([*np.log(P['y']),*[D.CKM[q][0] for q in('Vus','Vcb','Vub','gamma')],*[D.NU[q][0] for q in('s12','s13','s23')],math.log(D.NU['dm21'][0]),math.log(D.NU['dm31'][0])]); c=np.array([*np.log(P['m']),*P['V'][:4],*P['p'],*L0[6:]]); d=c-y
    Cd=np.zeros((n,n)); Cd[:9,:9]=P['C']; e2=np.array([D.NU[q][1]/D.NU[q][0] for q in('dm21','dm31')])
    for i,q in enumerate(('Vus','Vcb','Vub','gamma')): Cd[9+i,9+i]=D.CKM[q][1]**2
    for i,q in enumerate(('s12','s13')): Cd[13+i,13+i]=D.NU[q][1]**2
    Cd[15,15]=(d[15]/s23pull(c[15]))**2; Cd[16:,16:]=np.diag(e2**2)+(2*D.TH['nu'])**2*np.ones((2,2)); C9=np.diag([D.TH['mass']**2]*9); only=np.zeros((n,n)); only[:9,:9]=C9; rest=sum(t[3]**2 for t in chi2(P)[1][:4])
    full=T@C9@T.T; s=np.sqrt(np.diag(full)); print('0.5 %% of each mass as a factor of its wave: errors of the angles in per cent: Vus %.2f Vcb %.2f Vub %.2f s12 %.2f s13 %.2f s23 %.2f'%tuple(100*s[i]/abs(c[i]) for i in(9,10,11,13,14,15)),'; data: Vus %.2f s12 %.2f s13 %.2f'%tuple(100*math.sqrt(Cd[i,i])/c[i] for i in(9,13,14)))
    X=lambda C:float(d@np.linalg.solve(C,d))+rest
    print('chi2 of the 22 numbers: angles without errors of the steps %.2f ; with them %.2f ; and 0.93 %% for K as a whole %.2f'%(X(Cd+only),X(Cd+full),X(Cd+full+.0093**2*np.outer(gK,gK))))
    print('second route for the down quark as a direct term: alpha_3 k delta^(5/2) over m_d = %.2f per cent (1/alpha_3 = 30.6)'%(100/30.6*k*R**-2.5/P['F']['mq'][0]))
