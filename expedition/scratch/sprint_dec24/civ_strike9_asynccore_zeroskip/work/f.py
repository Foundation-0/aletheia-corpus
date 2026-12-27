import sys,time; sys.path.insert(0,'.')
from yosys_verify_zeroskip import *
from collections import Counter
src=read_rtl(); full='full' in sys.argv
pool=ThreadPoolExecutor(JOBS)
for top in DI[::-1]:
    nl,an=synth(top,src)
    p=protect(nl,an); ('local' in sys.argv) and (save(top,p), save(top+'_local',local_view(nl,an)))
    print(top,readback(p,src)[1:])
    c=Core(p); t=time.time()
    jobs,prob,info=di_jobs(c,range(256) if full else (1,255,170))
    jobs=[j for j in jobs if (j[1][0][0].startswith(('function','quench')))==('fn' in sys.argv)] if ('fn' in sys.argv or 'local' in sys.argv) else jobs
    print('problems',prob,{k:len(v) for k,v in info.items()},len(c.gates))
    def go(j):
        t=time.time(); r=sat_run(*j); return time.time()-t,r,j
    P=Counter();F=Counter();V=Counter();T=Counter()
    for d,r,j in pool.map(go,jobs):
        T[r[0][0]]=max(T[r[0][0]],d)
        for (l,ok,w),g in zip(r,j[1]):
            P[l]+=1;F[l]+=not ok;V[l]+=not w
            if not ok and F[l]<4: print('FAIL',l,g[1:])
    print(dict(P));print('fail',{k:v for k,v in F.items() if v});print('vac',{k:v for k,v in V.items() if v});print({k:round(v) for k,v in T.items()}, time.time()-t)
print(sat_run(PINS,[("pin."+n,"pin",n,v,"") for n,v in (("base","vac"),("induction","vac"),("persist","vpersist"),("ack","vack"))]))
