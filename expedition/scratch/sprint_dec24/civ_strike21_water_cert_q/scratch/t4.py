import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike21_water_cert_q/deliverable')
import water_engine as E
from fractions import Fraction as F
f=lambda x:round(float(x),3)
def show(tag,c):
    t=E.worst_time(c[2][0]); need=E.plant_dose_floor(c,t,500); r=E.at_time(c,need,None,t)
    C0,S=E.booster_policy(c); b=E.boosted_cell(c,C0,S)
    print(tag,'need',f(need),'Hsp',f(r[2]),'| C0',f(C0),'S',f(S),'H',f(b[1]),'cut',f(1-b[2]/r[4]),'cl',f(1-b[4]/need))
print('ages',{p:tuple(map(f,E.ages(p,(F(1),F(1)),F(0),F(24)))) for p in 'ABUE'})
for T0 in (22,23,24):
  for dT,dO,dL in [(F(1,2),F(0),F(0)),(F(0),F(1,8),F(0)),(F(0),F(0),F(1,32)),(F(1,4),F(1,8),F(1,32)),(F(1,2),F(1,8),F(1,32)),(F(1,4),F(1,4),F(1,64))]:
    show((T0,str(dT),str(dO),str(dL)),((F(T0),T0+dT),(F(5,2),F(5,2)+dO),(F(1),1+dL)))
for T,toc,lam in [(24,F(7,2),F(1)),(25,F(7,2),F(1)),(26,F(3),F(1)),(26,F(7,2),F(1)),(25,F(3),F(5,4)),(24,F(7,2),F(5,4)),(28,F(5,2),F(1))]:
    c=E.point(F(T),toc,lam); t=E.worst_time(lam); need=E.plant_dose_floor(c,t,500); r=E.at_time(c,need,None,t)
    age,(k,a_,b_)=E.lumped(F(T),toc,lam); cl,nl=E.march(E.dn(need),E.ONE,k,a_,b_,age,False)
    print(T,toc,lam,'need',f(need),'C',f(r[1]),'H',f(r[2]),'screen',f(age),f(E.fr(cl)),f(E.H_hi(c,nl)), 'Dage', f(t-E.entry('E',lam,t)))
