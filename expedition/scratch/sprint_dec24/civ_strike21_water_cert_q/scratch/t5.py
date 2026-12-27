import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike21_water_cert_q/deliverable')
import water_engine as E, json, time
from fractions import Fraction as F
f=lambda x:round(float(F(x)),4)
s=time.time()
c=E.cert1(); print({k:f(v) for k,v in c['claims'].items()}, c['scenario'])
for i in range(5):
    s=time.time()
    try:
        p=E.cert2([i])['claims']['pairs'][0]; print({k:(f(v) if k not in('name','axis','violation','fixed') else v) for k,v in p.items()},round(time.time()-s,2))
    except Exception as e: print(i,repr(e),round(time.time()-s,2))
s=time.time()
try:
    c=E.cert3(); print({k:f(v) for k,v in c['claims']['summary'].items()},round(time.time()-s,2))
except Exception as e: print(repr(e),round(time.time()-s,2))
for q in (("26",),("53/2",),("27",)):
    E.WARM["T"]=(q[0],"28")
    try:
        c=E.cert4(); d=c['claims']; print(q,{k:f(v) for k,v in d.items() if isinstance(v,str)},{k:f(v) for k,v in d['floors'].items()},c['corner'], min(f(x['H_at_needed']) for x in d['cells']));break
    except Exception as e: print(q,repr(e))
