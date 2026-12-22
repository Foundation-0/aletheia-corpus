from lift import *
import pickle,itertools
from threadpoolctl import threadpool_limits
l=Lift(5,3,F3T)
w=np.array([sum(all(l.g[h][p[i]][p[(i+1)%5]]==1 for i in range(5)) for p in itertools.permutations(range(5)))/120 for h in range(l.H)])
fi=float(sys.argv[1]);cuts=None;lo=None
with threadpool_limits(2):
    a,b=np.log(5000),np.log(3e6)   # 1/T0 range
    for z in range(8):
        inv=int(round(np.exp((a+b)/2)));ex=(1/inv-w)[:,None]*1.0
        r=run(l,fi,rounds=12,cuts=cuts,extra=ex,verb=False,q=2,tol=1e-9);cuts=r[4]
        if r[0]>1e-7:b=np.log(inv);lo=(inv,r[0]);pickle.dump((fi,inv,cuts[:len(r[2])-1],r[2],r[3]),open('stair_%g.pkl'%fi,'wb'))
        else:a=np.log(inv)
        print(fi,inv,'%.2e'%r[0],len(cuts),flush=True)
