import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/deliverable')
import cProfile,pstats
from coupled_oaro_zld_solver import *
ph=Phys(); d=dict(m_top=M_BRINE,sections=[dict(m_lo=3.0,P=75.0,sweeps=[[0.8,4.4]]),dict(m_lo=2.0,P=75.0,sweeps=[],bleed=0.4),dict(m_lo=1.25,P=75.0,sweeps=[])],j=10.0,hold=0.05)
p=cProfile.Profile(); p.enable(); arch_hybrid(ph,d,n=12,na=2); p.disable()
pstats.Stats(p).sort_stats('tottime').print_stats(9)
