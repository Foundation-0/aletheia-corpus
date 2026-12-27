import sys; sys.path.insert(0,'deliverable')
from carbon_engine import *

def g(a):
    try: return a,cell_job(a)
    except Exception as e: return a,repr(e)
if __name__=='__main__':
    js=[(i,j,1) for i in (3,4) for j in (0,4)]
    with multiprocessing.get_context('fork').Pool(8) as P:
        for a,r in P.imap(g,js): print(a, r if isinstance(r,str) else {k:float(r[k]) for k in ('base_th_min','staged_th_max','saving_th_min','saving_eq_min','yield_min','purity_min','T_peak_max','D_max','T_purge_min','water_shed')})
