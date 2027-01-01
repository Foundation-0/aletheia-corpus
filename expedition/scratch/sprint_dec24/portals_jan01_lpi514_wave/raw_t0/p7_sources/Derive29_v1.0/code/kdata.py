"""What do the data say about the leptons' matrix K?  (i) six free entries, (ii) five numbers of K + 1/2 = W c c^T + H s s^T, c = (c1,1,c3), s = (0,s2,1),
(iii) the same five from e, mu, tau with the neutrinos only, and with the quarks only, (iv) what each set predicts for the other.  -> kdata.json"""
from fast import *; import json
r=9.7892; x0=simple5(r); NMS=('W','H','c1','c3','s2'); rep={}
x6,f6=best(lambda q:chi2K(r,full(q)),Kof(r)[IU]); C6=curve(lambda q:chi2K(r,full(q)),x6); low=lambda q:np.linalg.eigvalsh(full(q)); e6=np.diag(1e-4*np.abs(x6)); G=np.array([(low(x6+e)-low(x6-e))/(2*e6[i,i]) for i,e in enumerate(e6)]).T; se=np.sqrt(np.diag(G@C6@G.T))
print('six free entries: chi2 %.2f'%f6); print('   '+'  '.join('%s %.3f(%.3f)'%(n,a,b) for n,a,b in zip(('K11','K12','K13','K22','K23','K33'),x6,np.sqrt(np.diag(C6))))); print('   eigenvalues '+'  '.join('%.4f(%.4f)'%z for z in zip(low(x6),se)))
rep['eig']=[float(low(x6)[0]),float(se[0])]; rep['simple']=list(map(float,x0))
def obs(q):
    P=out(r,K5(q)); w=P['w']; d=np.exp(np.log(P['m'])-P['E']['ly']); return np.array([P['p'][0],P['p'][1],P['p'][2],(w[1]**2-w[0]**2)/(w[2]**2-w[0]**2),math.sqrt(w[2]**2-w[0]**2)*1e3]+list(P['V'])+[d[IX[n]] for n in 'dsb'])
ON=['s12','s13','s23','dm21/dm31','m3','Vus','Vcb','Vub','gamma','md','ms','mb']
for nm,kw in(('all',{}),('neutrinos',dict(quarks=False)),('quarks',dict(nu=False))):
    f=lambda q:chi2K(r,K5(q),**kw); x,f0=best(f,x0.copy()); C=curve(f,x); s=np.sqrt(np.diag(C)); d=x-x0; print('%-10s chi2 %.2f ; with the simple values %.2f ; distance %.1f for 5 |'%(nm,f0,f(x0),d@np.linalg.solve(C,d)),' '.join('%s %.4f(%.4f)'%z for z in zip(NMS,x,s)))
    Z=np.array([obs(q) for q in np.random.default_rng(0).multivariate_normal(x,C,4000)]); lo,hi=np.percentile(Z,[16,84],axis=0); o=obs(x); rep[nm]=dict(x=list(map(float,x)),s=list(map(float,s)),C=C.tolist(),chi2=f0,chi2s=f(x0),obs={n:[float(a),float(l),float(h)] for n,a,l,h in zip(ON,o,lo,hi)})
    if nm!='all': print('     predicts '+'  '.join('%s %.4g (%.4g..%.4g)'%(n,*rep[nm]['obs'][n]) for n in(ON[5:] if nm=='neutrinos' else ON[:5])))
a,b=rep['neutrinos'],rep['quarks']; print('the two sets, difference over error:',' '.join('%s %+.1f'%(n,(p-q)/math.hypot(s,t)) for n,p,q,s,t in zip(NMS,a['x'],b['x'],a['s'],b['s'])))
json.dump(rep,open('kdata.json','w'),indent=1)
