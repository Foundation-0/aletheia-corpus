"""Is the quarks' rule D + (i/2)[n,K], D = (3/2, 1/2, r + 1/2), one of many?  K from e, mu, tau and the neutrinos alone (five numbers with their errors);
then the seven numbers of d, s, b and their mixing for 480 simple choices of D and of the factor of the commutator."""
from fast import *; import json, itertools
r=9.7892; E=env(r); R=json.load(open(HERE+'kdata.json'))['neutrinos']; x=np.array(R['x']); LC=np.linalg.cholesky(np.array(R['C'])); Cm=E['C']+np.diag([D.TH['mass']]*9)**2; ix=[IX[n] for n in 'dsb']
CQ=np.zeros((7,7)); CQ[:3,:3]=Cm[np.ix_(ix,ix)]; CQ[3,3]=D.CKM['Vus'][1]**2; CQ[4,4]=(D.CKM['Vcb'][1]/D.CKM['Vcb'][0])**2; CQ[5,5]=(D.CKM['Vub'][1]/D.CKM['Vub'][0])**2; CQ[6,6]=D.CKM['gamma'][1]**2
def q7(K,Dd,h):
    P=out(r,K,E,np.diag(Dd),h); d=np.log(P['m'])-E['ly']; return np.array([*d[ix],P['V'][0]-D.CKM['Vus'][0],math.log(P['V'][1]/D.CKM['Vcb'][0]),math.log(P['V'][2]/D.CKM['Vub'][0]),P['V'][3]-D.CKM['gamma'][0]])
T=[]
for D1,D2,D3,h in itertools.product((.5,1,1.5,2,2.5),(0,.5,1,1.5),(-1,-.5,0,.5,1,1.5),(.25,.5,.75,1)):
    g=lambda K:q7(K,(D1,D2,r+D3),h); y=g(K5(x)); J=np.array([(g(K5(x+LC[:,i]))-g(K5(x-LC[:,i])))/2 for i in range(5)]).T; V=CQ+J@J.T; T.append((float(y@np.linalg.solve(V,y)),D1,D2,D3,h,y,V))
T.sort(key=lambda t:t[0]); print(len(T),'choices; chi2 of 7 numbers')
for t in T[:6]: print('  %.1f  D = (%.1f, %.1f, r%+.1f), factor %.2f : d %+.1f %% s %+.1f %% b %+.1f %% Vus %+.4f Vcb %+.1f %% Vub %+.1f %% gamma %+.1f'%(*t[:5],100*t[5][0],100*t[5][1],100*t[5][2],t[5][3],100*t[5][4],100*t[5][5],t[5][6]))
y,V=T[0][5],T[0][6]; o=[1,2,3,4,5,6]; print('best without m_d: %.1f for 6'%(y[o]@np.linalg.solve(V[np.ix_(o,o)],y[o]))); c=np.array([t[0] for t in T]); print('below 20: %d ; below 40: %d ; below 100: %d ; median %.0f'%((c<20).sum(),(c<40).sum(),(c<100).sum(),np.median(c)))
