"""How much does the rule for Q say beyond the powers of delta in Y?  (asked for by the review of 1.0-rc1)
Y is held. K comes from e, mu, tau and the neutrinos alone. Six numbers of the quarks: V_us, V_cb, V_ub, gamma, m_s, m_b (and m_d as the seventh).
bits = log2 [ density that the rule gives to the measured values / density that random matrices Q with the same Y give ] ; random: Hermitian, sizes of the entries log-normal around 2 with a factor e^s, phases and signs free."""
from fast import *; import json
r=9.7892; E=env(r); R=json.load(open(HERE+'kdata.json'))['neutrinos']; x=np.array(R['x']); LC=np.linalg.cholesky(np.array(R['C'])); Cm=E['C']+np.diag([D.TH['mass']]*9)**2; ix=[IX[n] for n in 'sbd']
y2=r**-2/8**.5/math.sqrt(r); Y=y2*np.array([1/r,1,r]); rt=math.sqrt(1-E['shQ'])
MV=np.array([math.log(D.CKM['Vus'][0]),math.log(D.CKM['Vcb'][0]),math.log(D.CKM['Vub'][0]),math.radians(D.CKM['gamma'][0]),0,0,0]); SV=np.zeros((7,7))
for i,n in enumerate(('Vus','Vcb','Vub')): SV[i,i]=(D.CKM[n][1]/D.CKM[n][0])**2
SV[3,3]=math.radians(D.CKM['gamma'][1])**2; SV[4:,4:]=Cm[np.ix_(ix,ix)]
def seven(Q):
    N=np.diag(1/Y)@(-y2*Q)@np.diag(1/Y); w,U=np.linalg.eigh(np.diag(Y**-2.)+N.conj().T@N); i=np.argsort(-w); m=w[i]**-.5; A=np.diag([1,1,rt])@U[:,i]@np.diag(m); u,s,_=np.linalg.svd(A); i=np.argsort(s); m=s[i]; V=mixing(u[:,i])
    return np.array([math.log(V[0]),math.log(V[1]/E['fV']),math.log(V[2]/E['fV']),math.radians(V[3]),math.log(m[1])-E['ly'][IX['s']],math.log(m[2])-E['ly'][IX['b']],math.log(m[0])-E['ly'][IX['d']]])
def rule(q): K=K5(q); return seven(np.diag([1.5,.5,r+.5])+.5j*(nn@K-K@nn))
def logp(d,V): n=len(d); return -.5*d@np.linalg.solve(V,d)-.5*np.linalg.slogdet(2*math.pi*V)[1]
if __name__=='__main__':
    y=rule(x); J=np.array([(rule(x+LC[:,i])-rule(x-LC[:,i]))/2 for i in range(5)]).T; V=SV+J@J.T; six=slice(0,6); d=y-MV
    a6=logp(d[:6],V[:6,:6]); a7=logp(d,V); print('rule, K from leptons and neutrinos: chi2 of six %.2f, of seven %.2f'%(d[:6]@np.linalg.solve(V[:6,:6],d[:6]),d@np.linalg.solve(V,d)))
    rng=np.random.default_rng(5); n=150000
    for s in(.7,1.,1.4):
        Z=np.empty((n,7))
        for t in range(n):
            a=2*np.exp(s*rng.normal(size=6)); g=rng.choice([-1,1],3); p=np.exp(2j*math.pi*rng.random(3)); Q=np.array([[g[0]*a[0],a[3]*p[0],a[4]*p[1]],[0,g[1]*a[1],a[5]*p[2]],[0,0,g[2]*a[2]]],complex); Q=Q+np.triu(Q,1).conj().T; Z[t]=seven(Q)
        for k,ap,nm in((6,a6,'six'),(7,a7,'seven')):
            z=(Z[:,:k]-MV[:k])/np.array([1,1,1,math.pi/2,1,1,1])[:k]; q=np.sort((z**2).sum(1)); out=[]
            for c in(150,400,1000): R_=math.sqrt(q[c]); vol=math.pi**(k/2)/math.gamma(k/2+1)*R_**k*math.pi/2; out.append(math.log2(math.exp(ap)/(c/n/vol)))
            print('  sizes within e^%.1f: %-5s numbers, bits %s (radius of 400 nearest %.2f)'%(s,nm,' '.join('%.1f'%b for b in out),math.sqrt(q[400])))
    print('median of random matrices: ',' '.join('%s %.2f'%(a,b) for a,b in zip(('Vus','Vcb','Vub'),np.exp(np.median(Z[:,:3]-MV[:3],axis=0)))),'times the measured')
