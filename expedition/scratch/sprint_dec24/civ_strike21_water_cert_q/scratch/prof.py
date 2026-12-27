import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike21_water_cert_q/deliverable')
import water_engine as E, time, cProfile, pstats
s=time.time(); E.cliff_pair(0); print('exist',time.time()-s)
s=time.time(); [E.cliff_pair(i) for i in (1,2,3,4)]; print('others',time.time()-s)
p=cProfile.Profile(); p.enable(); [E.cell_record((i,2,j)) for i in (2,20) for j in range(12)]; p.disable()
pstats.Stats(p).sort_stats('tottime').print_stats(14)
