import sys,time,json
sys.path.insert(0,'.'); import yosys_verify_asynccore as v
from concurrent.futures import ThreadPoolExecutor
t=sys.argv[1]; src=v.read_rtl()
nl=v.synth(t,src); core=v.core_of(nl); print(t,v.census(nl)[1])
jobs,prob=v.core_jobs(core,cases=(1,182,255) if 'mac' in t else None); print(len(jobs),'problems',prob)
def go(j):
    t0=time.time(); r=v.sat_run(*j); return time.time()-t0,r
with ThreadPoolExecutor(6) as p:
    for dt,r in p.map(go,jobs): print(t,'%.1fs'%dt,sorted({k.split()[0] for k in r}),len(r),'bad',[k for k,o in r.items() if not o],flush=True)
