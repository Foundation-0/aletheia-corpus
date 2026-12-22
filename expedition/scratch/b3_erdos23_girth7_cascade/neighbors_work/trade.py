# U-4: T0 threshold at f=1/25 and linear trade-off, 279 structures (triangle-free, 3 colours)
from lift import *
import pickle,itertools
from threadpoolctl import threadpool_limits
l=Lift(5,3,F3T);print([l.info[b] for b in range(l.nb)])
w=np.zeros(l.H)
for h in range(l.H):
    g=l.g[h];w[h]=sum(all(g[p[i]][p[(i+1)%5]]==1 for i in range(5)) for p in itertools.permutations(range(5)))/120
print('closed walk max',w.max())
with threadpool_limits(4):
    cuts=None
    for inv in map(float,sys.argv[1:]):
        ex=(1/inv-w)[:,None]
        r=run(l,25,rounds=25,cuts=cuts,extra=ex,verb=False,q=2);cuts=r[4];print('T0=1/%g t=%.3e cuts %d'%(inv,r[0],len(cuts)),flush=True)
        if r[0]>1e-7:pickle.dump((inv,cuts,r[2],r[3],r[0]),open('trade_%g.pkl'%inv,'wb'))
