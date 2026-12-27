import sys,time; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/deliverable')
import coupled_oaro_zld_solver as Z
from coupled_oaro_zld_solver import *
print(M_FEED,M_BRINE,pi_m(M_FEED)/1e5,pi_m(M_BRINE)/1e5,phi(M_BRINE),lngam(1.0))
for g in (35,70,100,150,200,250): 
    m=m_of_gL(g); print(g,m,pi_m(m)/1e5,(1+m*MNACL)/(VKG+VSALT*m))
ph=Phys()
print(ph.A,ph.B,ph.K,ph.wf)
def show(r):
    print({k:(round(v,5) if isinstance(v,float) and abs(v)>1e-4 else v) for k,v in r.items() if k[0]!='_' and k!='loss'})
    print('   ',{k:round(v,3) for k,v in r['loss'].items()})
t=time.time(); show(arch_ro_mvr(ph,dict(m_ro=1.30,P=75.0))); print(time.time()-t)
t=time.time(); show(arch_batch_mvr(ph,dict(m_ro=1.30,j=10.0,hold=0.05),n=24)); print(time.time()-t)
t=time.time(); show(arch_hybrid(ph,dict(m_top=M_BRINE,sections=[dict(m_lo=3.0,P=75.0,sweeps=[[0.8,4.4]]),dict(m_lo=2.0,P=75.0,sweeps=[],bleed=0.4),dict(m_lo=1.25,P=75.0,sweeps=[])],j=10.0,hold=0.05),n=24)); print(time.time()-t)
t=time.time(); show(arch_cascade(ph,dict(P=75.0,sweep_ratio=0.5,m_in=[1.9,2.5,3.4]),n=24)); print(time.time()-t)
