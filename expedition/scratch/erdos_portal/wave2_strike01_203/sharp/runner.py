import sys,runpy
from time import monotonic_ns as ns
r='[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/wave2-erdos-203/erdos_203/'
P=runpy.run_path('a.py')['family'](1441440)
for name,fn in [('projection','project'),('projection_oracle','recheck')]:
    if len(sys.argv)>1 and name!=sys.argv[1]:continue
    f=runpy.run_path(r+name+'.py')[fn]
    for D in [5040,720720,1441440]:
        t=ns()
        pool=[(p,d,a,b) for d,p,a,b in P if D%d==0]
        print(D,f(pool,D),(ns()-t)//1000000)
