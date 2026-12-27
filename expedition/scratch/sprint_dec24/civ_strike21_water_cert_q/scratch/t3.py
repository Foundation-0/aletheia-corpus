import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike21_water_cert_q/deliverable')
import water_engine as E
from fractions import Fraction as F
from multiprocessing import get_context
f=lambda x:round(float(x),3)
def run(a):
    (va,vb,vu,ve,ra,rb,vw,k2,Y,Tlo,Thi)=a
    E._CUM.clear()
    for p,v in zip('ABUE',(va,vb,vu,ve)): E.SPEC['pipes'][p]['volume']=str(v)
    E.SPEC['pipes']['A']['rough']=ra;E.SPEC['pipes']['B']['rough']=rb
    k=E.SPEC['kinetics']; k['vw20']=vw; k['k2_20']=k2; k['Y20']=str(Y)
    out=[str(a)]
    dT,dO,dL=F(1,2),F(1,8),F(1,32)
    for tag,c in [('coolpt',E.point(F(Tlo),F(5,2),F(1))),('cool',((F(Tlo),Tlo+dT),(F(5,2),F(5,2)+dO),(F(1),1+dL))),('hot',((Thi-dT,F(Thi)),(F(7,2)-dO,F(7,2)),(F(5,4)-dL,F(5,4)))),('hotpt',E.point(F(Thi),F(7,2),F(5,4)))]:
        t=E.worst_time(c[2][0])
        need=E.plant_dose_floor(c,t,500); r=E.at_time(c,need,None,t)
        C0,S=E.booster_policy(c); b=E.boosted_cell(c,C0,S)
        out.append(' '.join(map(str,('  ',tag,'need',f(need),'Hsp',f(r[2]),'| C0',f(C0),'S',f(S),'H',f(b[1]),'cut',f(1-b[2]/r[4]),'cl',f(1-b[4]/need)))))
    T,toc,lam=F(27),F(16,5),F(6,5); c=E.point(T,toc,lam); t=E.worst_time(lam)
    age,(k,a_,b_)=E.lumped(T,toc,lam)
    for C0 in (F(2),F(3),F(4)):
        cl,nl=E.march(E.dn(C0),E.ONE,k,a_,b_,age,False)
        r=E.at_time(c,C0,None,t)
        out.append('  c1 C0 %s screen C %s H %s | D C %s H %s'%(C0,f(E.fr(cl)),f(E.H_hi(c,nl)),f(r[1]),f(r[2])))
    return '\n'.join(out)
L=[]
for v in [(1400,900,60,90,'2','2'),(1700,1050,60,90,'3/2','3/2'),(1700,1050,60,80,'2','2')]:
    for vw,k2,Y in [('1/600','3/500',60),('1/800','3/500',60),('1/800','1/125',55)]:
        L.append(v+(vw,k2,Y,22,28))
with get_context('fork').Pool() as p:
    for x in p.imap(run,L): print(x)
