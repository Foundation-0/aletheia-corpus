import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike21_water_cert_q/deliverable')
import water_engine as E, json, time
from fractions import Fraction as F
f=lambda x:round(float(F(x)),4)
for T,C0,lam in [(F(27),F(3),F(1)),(F(27),F(31,10),F(1)),(F(55,2),F(3),F(1)),(F(55,2),F(16,5),F(1)),(F(109,4),F(31,10),F(1))]:
    toc=F(7,2); t=E.worst_time(lam); r=E.at_time(E.point(T,toc,lam),C0,None,t); age,ks=E.lumped(T,toc,lam); cl,nl=E.march(E.dn(C0),E.ONE,*ks,age,False)
    print(f(T),f(C0),'D',f(r[1]),f(r[2]),'screen',f(E.fr(cl)),f(E.H_hi(E.point(T,toc,lam),nl)))
s=time.time(); c=E.build(); print('build',round(time.time()-s,2))
for p in c[E.NAMES[1]]['claims']['pairs']: print(p['name'],p['fixed'],{k:f(v) for k,v in p.items() if k not in('name','axis','violation','fixed')})
print({k:f(v) for k,v in c[E.NAMES[2]]['claims']['summary'].items()})
d=c[E.NAMES[3]]['claims']; print({k:f(v) for k,v in d.items() if isinstance(v,str)},{k:f(v) for k,v in d['floors'].items()},c[E.NAMES[3]]['corner'])
