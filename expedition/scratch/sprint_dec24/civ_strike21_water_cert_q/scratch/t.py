import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike21_water_cert_q/deliverable')
import water_engine as E, time, json
from fractions import Fraction as F
f=lambda x:round(float(x),4)
for lam in (F(1),F(5,4)):
    print('ages',lam,{p:tuple(map(f,E.ages(p,(lam,lam),F(0),F(24)))) for p in 'ABUE'}, f(E.worst_time(lam)))
for T,toc,lam in [(18,2.5,1),(18,3.5,1),(22,3,1),(24,3,1.1),(26,3,1.1),(27,3.2,1.2),(28,3.5,1.25)]:
    c=E.point(F(T),F(toc),F(lam)); t=E.worst_time(F(lam))
    s=time.time()
    need=E.plant_dose_floor(c,t,500); r=E.at_time(c,need,None,t)
    C0,S=E.booster_policy(c); b=E.boosted_cell(c,C0,S)
    print(T,toc,lam,'need',f(need),'H',f(r[2]),f(r[3]),'| boost',f(C0),f(S),'C',f(b[0]),'H',f(b[1]),'cut',f(1-b[2]/r[4]),'cl',f(1-b[4]/need), round(time.time()-s,2))
try: print(json.dumps(E.cert1(),indent=1))
except Exception as e: print(repr(e))
