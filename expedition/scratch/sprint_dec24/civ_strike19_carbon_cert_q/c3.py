import sys,time; sys.path.insert(0,'deliverable')
from carbon_engine import *
if __name__=='__main__':
    t=time.time()
    js=[(i,j,l) for i in (0,3) for j in (0,2,4) for l in (0,1)]
    with multiprocessing.get_context('fork').Pool(8) as P:
        for r in P.imap(cell_job,js): print({k:(round(float(v),6) if isinstance(v,Q) else v) for k,v in r.items()})
    print(time.time()-t)
