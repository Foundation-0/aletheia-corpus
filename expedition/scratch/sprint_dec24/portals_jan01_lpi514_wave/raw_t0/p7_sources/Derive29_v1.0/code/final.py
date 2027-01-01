"""Final numbers of the article at the step read off all 23 numbers: 29 rows with computed, measured, errors -> rows.json"""
from low import *; import json
RB=9.7892
def jac(P):
    ex=extra(P['z']); L=P['L']; J=np.zeros((9,9))
    for j,n in enumerate(RN.NM):
        if n in KEY: h=.002; k=KEY[n]; J[:,j]=(np.log(RN.measured(L,**{k:RN.INP[k]*(1+h)},**ex))-np.log(P['y']))/math.log(1+h)
        else: J[j,j]=1
    return J
P=predict(RB); m=lowmass(P); f=lowforce(P); Ji=np.linalg.inv(jac(P)); Cd=Ji@P['C']@Ji.T; Ct=Ji@(np.diag([D.TH['mass']]*9)**2)@Ji.T; sd=np.sqrt(np.diag(Cd)); stt=np.sqrt(np.diag(Ct))
ref={n:(RN.INP[KEY[n]] if n in KEY else LEP[n]) for n in RN.NM}; rows=[]
def row(key,c,meas,ed,et,**k): rows.append(dict(key=key,c=float(c),m=None if meas is None else float(meas),ed=float(ed),et=float(et),**k))
row('alpha',f['alpha0'],137.035999,0,.35/137); a=P['z']['inv']; s2=a[1]/(a[0]+a[1]); e2=.25/(a[0]+a[1])*math.hypot(1-s2,s2)/s2
row('s2',f['s2Z'],.23122,.00006/.23122,e2); row('als',f['asZ'],.1180,.0009/.118,.25/a[2]*.118/.1077); row('mH',P['mH'],125.20,.11/125.2,2.5/125.2); row('v',174.104,174.104,0,0)
for n in ('t','c','u','b','s','d','tau','mu','e'): i=RN.NM.index(n); row('m_'+n,m[n],ref[n],sd[i],stt[i])
V=P['V']; 
for n,x in zip(('Vus','Vcb','Vub','gamma'),V): row(n,x,D.CKM[n][0],D.CKM[n][1]/D.CKM[n][0],0)
row('theta',0,None,0,0); w=P['w']*1e3; row('m1',w[0],None,0,.05); row('m2',w[1],math.sqrt(D.NU['dm21'][0])*1e3,.0047,.05); row('m3',w[2],math.sqrt(D.NU['dm31'][0])*1e3,.0028,.05)
p=P['p']; row('s12',p[0],D.NU['s12'][0],D.NU['s12'][1]/D.NU['s12'][0],0); row('s13',p[1],D.NU['s13'][0],D.NU['s13'][1]/D.NU['s13'][0],0); row('s23',p[2],D.NU['s23'][0],.025/.48,0); row('dCP',180,211,33/211,0); row('M1',0,None,0,0); row('M2',0,None,0,0); row('rho',P['z']['rho'],2.24,.02/2.24,0)
json.dump(dict(rows=rows,mbb=P['mbb']*1e3,sum=float(w.sum()),M=P['z']['M'],vR=P['z']['vR'],m0=P['z']['m0'],aUi=P['z']['aUi'],k=P['z']['k'],yt=float(P['z']['yt'])),open('rows.json','w'),indent=1)
for r in rows: print('%-6s %.5g  %s  ratio %s  data %.2f%% steps %.2f%%'%(r['key'],r['c'],r['m'],'-' if not r['m'] else '%.4f'%(r['c']/r['m']),100*r['ed'],100*r['et']))
print(len(rows),'rows; mbb %.2f sum %.1f'%(P['mbb']*1e3,w.sum()))
