import sys,time; sys.path.insert(0,'deliverable')
from carbon_engine import *
def j(a):
    t=time.time()
    try: r=enc(job_hot(a))
    except Exception as e: r=repr(e)
    return a[:3],r,time.time()-t
if __name__=='__main__':
    L1,H1=C1['leak'],C1['hold']
    js=[("runaway", L1, H1, None), ("lumped", L1, H1, None), ("air", L1, H1, C1["air"]),
           ("inert", L1, H1, C1["inert"]), ("purged", C1["purge"]["leak"], H1, C1["purge"]["p0"]),
           ("safe", C2["leak_safe"], C2["hold"], None), ("runaway", C2["leak_runaway"], C2["overrun"], None)]
    with multiprocessing.get_context('fork').Pool(7) as P:
        for r in P.imap_unordered(j,js): print(r)
