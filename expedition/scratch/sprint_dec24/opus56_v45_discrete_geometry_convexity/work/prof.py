import importlib.util,sys,time
from pathlib import Path
p=Path(__file__).resolve().parent.parent/'deliverable/src/verify_package.py'
s=importlib.util.spec_from_file_location('v',p); v=importlib.util.module_from_spec(s); s.loader.exec_module(v)
r=v.Rng(5); t=time.time(); w=sys.argv[1]
if w=='helly':
    for d,n in ((1,3),(1,4),(2,4),(2,5),(3,5)): v.helly_cert(r,d,n); print(w,d,n,time.time()-t,flush=True)
if w=='sep':
    for d,m in ((1,3),(2,3),(2,4),(2,6),(3,4),(3,6),(4,5)): v.separation_cert(r,d,m); print(w,d,m,time.time()-t,flush=True)
if w=='pick':
    for i,x in enumerate(v.named_polygons()): c=v.polygon_cert(x); print(w,i,v.verdict(*c),time.time()-t,flush=True)
if w=='rand':
    for z in (1,2,3,5,8,12,16): c=v.random_polygon(r,z); print(w,z,v.verdict(*c),time.time()-t,flush=True)
if w=='ref':
    for m,n in ((1,2),(2,2),(2,3),(3,3),(3,4),(2,5),(4,4)): v.refutation_cert(r,m,n); v.farkas_cert(r,m,n); print(w,m,n,time.time()-t,flush=True)
if w=='small': print(v.small_case_report(),time.time()-t)
if w=='all':
    b=v.valid_certificates(); print(len(b),time.time()-t,flush=True)
    bad=[(k,f,v.verdict(k,f)) for k,f in b if v.verdict(k,f)]; print('bad',bad[:5],flush=True)
    import collections
    seen=collections.Counter(); r=v.Rng(v.SEED)
    for i in range(20000): seen[v.verdict(*v.mutate(r,b))]+=1
    print(sorted(seen.items()),set(v.FAULTS)-set(seen),time.time()-t,flush=True)
    for k,f in b: v.recheck_meaning(k,f)
    print('rechecked',time.time()-t,flush=True)
