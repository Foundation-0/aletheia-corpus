import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
import lp_r1_del
def run(c):
    t,b,M=c
    try:
        obj,_,_=lp_r1_del.check(t,b,M)
        return (t,b,M,obj)
    except Exception as e:
        return (t,b,M,str(e))
if __name__ == '__main__':
  cells=[(2,12,2269),(4,10,4497),(6,8,9060),(8,6,18476),(10,4,38045),(12,2,78957),
         (1,13,1550),(3,11,3138),(5,9,6399),(7,7,13143),(9,5,27171),(11,3,56499)]
  with Pool(12) as p:
    for r in p.imap_unordered(run,cells):
        print(r, "INFEASIBLE(+1 possible)" if isinstance(r[3],float) and r[3]>1e-7 else "", flush=True)
