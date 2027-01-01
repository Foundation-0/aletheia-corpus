"""Relations without delta and without v: what the rules give (full matrices), a closed short form, and what is measured at v_R (data of 2026)."""
from low import *
RB=9.7892; P=predict(RB); ex=extra(P['z']); y=P['y']; C=P['C']; o=P['o']; I={n:i for i,n in enumerate(RN.NM)}; m=P['m']
def rat(e): v=np.zeros(9); [v.__setitem__(I[n],p) for n,p in e.items()]; return math.exp(v@np.log(y)),math.sqrt(v@C@v),math.exp(v@np.log(m))
s3=math.sqrt(3); rows=[]
def line(nm,short,e): a,s,c=rat(e); rows.append((nm,short,c,a,s)); print('%-26s short %.5g  matrices %.5g  measured %.5g +- %.2f %%  | short off %+.2f %% (%+.1f)  matrices off %+.2f %% (%+.1f)'%(nm,short,c,a,100*s,100*(short/a-1),math.log(short/a)/s,100*(c/a-1),math.log(c/a)/s))
print('log vR %.3f  P.z x %.3f'%(P['L'],P['z']['x']))
line('m_u m_t/m_c^2 = 1/sqrt3',1/s3,dict(u=1,t=1,c=-2)); line('m_e v/m_mu^2 = 8',8,dict(e=1,mu=-2)); line('m_tau^5/(m_mu^3 v^2)=3^2.5/32',3**2.5/32,dict(tau=5,mu=-3))
line('m_b/m_tau = 1/sqrt2',2**-.5,dict(b=1,tau=-1)); line('m_s/m_mu = 1/4',.25,dict(s=1,mu=-1)); line('m_d/m_e = 8/3',8/3,dict(d=1,e=-1)); line('m_c/m_mu = sqrt8',8**.5,dict(c=1,mu=-1)); line('m_u/m_e = 2/sqrt3',2/s3,dict(u=1,e=-1))
line('m_tau/m_mu = sqrt3 r',s3*RB,dict(tau=1,mu=-1)); line('m_s/m_d = (3/32) r^2.5 /..',(1/16/2**.5)/(2/3)*RB**2.5,dict(s=1,d=-1))
print('power laws against measured at vR:'); T=dict(t=(8,0),b=(1.5,3),tau=(3,3),c=(8,5),s=(1/16,5),mu=(1,5),u=(8/3,10),d=(128/9,10),e=(2,10)); d=[]
for n in RN.NM: c,p=T[n]; z=math.sqrt(c/32)*RB**(-p/2); d.append(math.log(z/y[I[n]])); print('   %-4s %.4e  power law %.4e  %+.2f %%  (error %.2f %%)   matrices %+.2f %%'%(n,y[I[n]],z,100*(math.exp(d[-1])-1),100*math.sqrt(C[I[n],I[n]]),100*(m[I[n]]/y[I[n]]-1)))
d=np.array(d); CT=C+np.diag([.005]*9)**2; print('chi2 of 9: %.1f (0.2 %% for the steps), %.1f (with 0.5 %%) ; matrices %.1f'%(d@np.linalg.solve(C,d),d@np.linalg.solve(CT,d),np.log(m/y)@np.linalg.solve(CT,np.log(m/y))))
V=P['V']; fV=o['fV']; print('CKM computed low',np.round(V,5)); print('closed: Vus sqrt(d/2) %.4f ; tan2 %.4f ; Vcb 3d/8 %.5f -> low %.5f ; Vub d^2/3 %.6f -> low %.6f'%(math.sqrt(.5/RB),math.sin(.5*math.atan(1.4635/3)),.375/RB,.375/RB/fV,1/3/RB**2,1/3/RB**2/fV))
p=P['p']; b=Kof(RB)[0,2]; print('s12 %.4f 3d %.4f | s13 %.5f (b d)^2 %.5f | s23 %.4f'%(p[0],3/RB,p[1],(b/RB)**2,p[2])); tt=math.tan(2*math.asin(.22517)); print('sin13 = 3 d tan 2thC = %.4f ; measured %.4f'%(3/RB*tt,math.sqrt(.02237)))
print('1/alpha_U from tau/mu: %.3f ; lengths %.3f'%(rat(dict(tau=1,mu=-1))[0]**2/12+.25,lengths(RB)['aUi']))
print('nu masses',P['w']*1e3,'mbb',P['mbb']*1e3,'sum',P['w'].sum()*1e3,'signs',np.sign(P['sw'])); print('low',lowmass(P)); print('force',lowforce(P),'inv',P['z']['inv'],'mH',P['mH'],'Mt',P['Mt'],'M %.3e vR %.4e m0 %.3e aU %.3f k %.5e'%(P['z']['M'],P['z']['vR'],P['z']['m0'],P['z']['aUi'],P['z']['k']),'lam',P['lamth'],'f',P['z']['f1'],P['z']['f2'],P['z']['f3'],'rho',P['z']['rho'],'Mc',P['z']['Mc'],'tens',P['z']['tens'],P['z']['parts'])
x=chi2(P,True)
