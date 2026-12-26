from lift import *
from threadpoolctl import threadpool_limits
n,k=int(sys.argv[1]),int(sys.argv[2]);F=forb(k)
if k<=4:
    print(sorted(F)==sorted({3:F3+[],4:F4}.get(k,F)) if 1 else 0,[tuple(sorted(x)) for x in F])
l=Lift(n,k,F);print(n,k,l.H,l.info[-1],flush=True)
with threadpool_limits(2):
    for fi in map(float,sys.argv[3:]):
        r=run(l,fi,rounds=20,verb=False);print(n,k,fi,r[0],len(r[4]),flush=True)
