import sys,time; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/work')
import fast; Z=fast.Z; ph=Z.Phys(); B=Z.M_BRINE
d=dict(m_top=B,sections=[dict(m_lo=3.0,P=75.0,sweeps=[[0.8,4.4]]),dict(m_lo=2.0,P=75.0,sweeps=[],bleed=0.4),dict(m_lo=1.25,P=75.0,sweeps=[])],j=10.0,hold=0.05)
c=dict(P=75.0,sweep_ratio=0.402,m_in=[1.5783,3.5044])
for a,x in (('hybrid',d),('cascade',c),('ro_mvr',dict(m_ro=1.3,P=75.0)),('batch_mvr',dict(m_ro=1.3,j=10.,hold=.05))):
    r=[]
    for f in (fast.off,fast.on):
        f(); t=time.time(); q=Z.ARCH[a](ph,x,n=12,na=2); r.append((q['SEC'],q['membrane_area'],q['closure'],time.time()-t))
    print(a,r, 'rel',abs(r[0][0]/r[1][0]-1),abs(r[0][1]/r[1][1]-1))
