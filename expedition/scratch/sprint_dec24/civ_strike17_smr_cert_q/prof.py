import sys,cProfile,pstats; sys.path.insert(0,'deliverable')
import smr_engine as E
p=E.num(E.BASE); g=E.make_grid(40*3600,1200)
cProfile.run('E.safe_tube(p,p,g)','/tmp/smr_prof')
print(len(g)); pstats.Stats('/tmp/smr_prof').sort_stats('tottime').print_stats(14)
