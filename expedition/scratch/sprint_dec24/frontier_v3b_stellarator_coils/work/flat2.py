"""flat-B20 branch: high accuracy + continuation in iota (law iota ~ delta^p) + iota-source localisation"""
from flat import *
from numpy import pi
t0=time.time(); x=pickle.load(open('flat_None.pkl','rb')); 
def tail(K,n,x0,iota,well=None):
    K0=(len(x0)-2)//2; return solve(np.append(1,x0[:K0]),np.append(0,x0[K0:2*K0]),2,x0[-2],x0[-1],iota=iota,well=well,K=K,n=n,it=25)
for K,n in ((9,61),(12,81)):
    y,a=tail(K,n,x,.42); b=nae2(np.append(1,y[:K]),np.append(0,y[K:2*K]),2,y[-2],y[-1],121)
    print('K=%d n=%d B20var=%.2e (n=121: %.2e) iota=%.9f kmax=%.4f d2V=%.3f %.0fs'%(K,n,a['B20var'],b['B20var'],a['iota'],a['kap'].max(),a['d2V'],time.time()-t0))
print('localisation: iota-source density share by toroidal sector [0,pi/4],[pi/4,pi/2] of the half period')
for nm,(rc,zs,nf,e,b) in {'flat':(np.append(1,y[:12]),np.append(0,y[12:24]),2,y[-2],y[-1]),'r2 5.1':([1,.155,.0102],[0,.154,.0111],2,.64,-.00322)}.items():
    a=nae2(rc,zs,nf,e,b,121); q,tau,s,dl,ph=a['q'],a['tau'],a['sig'],a['dl'],a['ph']; sh=2*q*tau*dl; m=np.minimum(ph,pi-ph)>pi/4; print(nm,'share near phi=pi/2: iota-source %.3f'%(sh[m].sum()/sh.sum()),'bound iota/((L/2pi)max tau)=%.3f  iota/((L/2pi) rms tau)=%.3f'%(abs(a['iota'])/(a['lp']*abs(tau).max()),abs(a['iota'])/(a['lp']*np.sqrt((tau**2*dl).sum()/dl.sum()))))
z=y; 
for io in (.36,.3,.24,.18,.12,.08,.05):
    try: z,a=tail(12,81,z,io); print('iota=%.3f B20var=%.1e kappa swing=%.4f taumax=%.3f eta=%.3f b2c=%.3f d2V=%.2f R1=%.4f Z1=%.4f'%(a['iota'],a['B20var'],a['kap'].max()-a['kap'].min(),abs(a['tau']).max(),z[-2],z[-1],a['d2V'],z[0],z[12]),'%.0fs'%(time.time()-t0),flush=True)
    except Exception as ex: print(io,repr(ex)); break
