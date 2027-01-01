"""Data vector, covariance and pulls of the 23 numbers (Table A1 and two csv files), so that chi^2 can be repeated without these programs."""
from fit import *; import json, csv
P=predict(9.7892); X,T=chi2(P); T={t[0]:t for t in T}; R={r['key']:r for r in json.load(open('rows.json'))['rows']}
NN=['1/alpha_Y','1/alpha_2','1/alpha_3','m_H']+['ln m_'+n for n in RN.NM]+['Vus','Vcb','Vub','gamma','s12','s13','s23','ln dm21','ln dm31','ln rho^(1/4)']; n=len(NN); C=np.zeros((n,n)); y=np.zeros(n); c=np.zeros(n)
a=P['z']['inv']
for i in range(3): y[i]=MEASF[i]; c[i]=a[i]; C[i,i]=D.TH['inv']**2+(.07 if i==2 else .01)**2
y[3],c[3],C[3,3]=D.MH[0],P['mH'],D.TH['mH']**2+D.MH[1]**2
y[4:13]=np.log(P['y']); c[4:13]=np.log(P['m']); C[4:13,4:13]=P['C']+np.diag([D.TH['mass']]*9)**2
for i,k in enumerate(('Vus','Vcb','Vub','gamma')): y[13+i],c[13+i],C[13+i,13+i]=D.CKM[k][0],P['V'][i],D.CKM[k][1]**2
for i,k in enumerate(('s12','s13')): y[17+i],c[17+i],C[17+i,17+i]=D.NU[k][0],P['p'][i],D.NU[k][1]**2
y[19],c[19]=D.NU['s23'][0],P['p'][2]; C[19,19]=((c[19]-y[19])/s23pull(c[19]))**2       # NuFIT 7.0 is not Gaussian: 1 and 3 sigma joined ; this is the effective error at the computed value
w=P['w']; dm=np.array([w[1]**2-w[0]**2,w[2]**2-w[0]**2]); m0=np.array([D.NU['dm21'][0],D.NU['dm31'][0]]); e=np.array([D.NU['dm21'][1],D.NU['dm31'][1]])/m0; y[20:22]=np.log(m0); c[20:22]=np.log(dm); C[20:22,20:22]=np.diag(e**2)+(2*D.TH['nu'])**2*np.ones((2,2))
y[22],c[22],C[22,22]=math.log(D.RHO[0]),math.log(P['z']['rho']),(D.RHO[1]/D.RHO[0])**2
d=c-y; X2=d@np.linalg.solve(C,d)
with open('data_vector.csv','w',newline='') as f:
    g=csv.writer(f); g.writerow(['quantity','measured','computed','total error','pull']); [g.writerow([NN[i],'%.8g'%y[i],'%.8g'%c[i],'%.4g'%math.sqrt(C[i,i]),'%+.2f'%(d[i]/math.sqrt(C[i,i]))]) for i in range(n)]
with open('covariance.csv','w',newline='') as f: g=csv.writer(f); g.writerow(['']+NN); [g.writerow([NN[i]]+['%.6g'%v for v in C[i]]) for i in range(n)]
print('chi2 from the two files: %.2f for %d numbers'%(X2,n)); s=np.sqrt(np.diag(C))
for i in range(n): print('%-14s %.6g %.6g  error %.3g pull %+.1f'%(NN[i],y[i],c[i],s[i],d[i]/s[i]))
cq=C[4:13,4:13]/np.outer(s[4:13],s[4:13]); print('correlations of ln m:',RN.NM); print(np.round(cq,2))
ms=dict(D.NU); print('error budget of masses at v_R (%):'); 
B={}
ex=extra(P['z'])
for k,e in RN.ERR.items(): B[k]=100*(np.log(RN.measured(P['L'],**{k:RN.INP[k]+e},**ex))-np.log(RN.measured(P['L'],**{k:RN.INP[k]-e},**ex)))/2
for k in B: print('  %-5s'%k,' '.join('%s %+.2f'%(n,v) for n,v in zip(RN.NM,B[k])))
