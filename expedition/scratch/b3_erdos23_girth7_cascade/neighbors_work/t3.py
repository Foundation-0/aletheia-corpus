from lift import *
import cProfile,pstats
from threadpoolctl import threadpool_limits
l=Lift(5,4,F4)
with threadpool_limits(8):
    pr=cProfile.Profile();pr.enable();r=run(l,75,rounds=1);pr.disable();pstats.Stats(pr).sort_stats('tottime').print_stats(9)
