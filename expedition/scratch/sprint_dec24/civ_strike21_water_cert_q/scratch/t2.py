import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike21_water_cert_q/deliverable')
import water_engine as E
from fractions import Fraction as F
from multiprocessing import get_context
f=lambda x:round(float(x),3)
def run(a):
    (va,vb,vu,ve,vw,k2,Y,Tlo,Thi)=a
    E._CUM.clear()
    for p,v in zip('ABUE',(va,vb,vu,ve)): E.SPEC['pipes'][p]['volume']=str(v)
    k=E.SPEC['kinetics']; k['vw20']=vw; k['k2_20']=k2; k['Y20']=str(Y)
    out=[str(a)]
    for T,toc,lam in [((Tlo,Tlo+1),(F(5,2),F(27,10)),(1,F(17,16))),((Thi-1,Thi),(F(33,10),F(7,2)),(F(19,16),F(5,4)))]:
        c=((F(T[0]),F(T[1])),tuple(map(F,toc)),tuple(map(F,lam))); t=E.worst_time(F(lam[0]))
        need=E.plant_dose_floor(c,t,500); r=E.at_time(c,need,None,t)
        C0,S=E.booster_policy(c); b=E.boosted_cell(c,C0,S)
        out.append(' '.join(map(str,('  need',f(need),'Hsp',f(r[2]),'| C0',f(C0),'S',f(S),'H',f(b[1]),'cut',f(1-b[2]/r[4]),'cl',f(1-b[4]/need)))))
    T,toc,lam=F(27),F(16,5),F(6,5); c=E.point(T,toc,lam); t=E.worst_time(lam)
    age,(k,a_,b_)=E.lumped(T,toc,lam)
    for C0 in (F(2),F(5,2),F(3)):
        cl,nl=E.march(E.dn(C0),E.ONE,k,a_,b_,age,False)
        r=E.at_time(c,C0,None,t)
        out.append('  c1 C0 %s screen C %s H %s | D C %s H %s'%(C0,f(E.fr(cl)),f(E.H_hi(c,nl)),f(r[1]),f(r[2])))
    return '\n'.join(out)
L=[]
for v in [(1300,800,80,100),(1300,800,80,120),(1300,800,80,140),(1500,900,60,120),(1500,900,60,140)]:
    for vw,k2,Y in [('1/800','17/2000',50),('1/600','17/2000',50),('1/600','3/500',60)]:
        L.append(v+(vw,k2,Y,20,28))
with get_context('fork').Pool() as p:
    for x in p.imap(run,L): print(x)
