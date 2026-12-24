from lift import *
import pickle
from threadpoolctl import threadpool_limits
F54=F4+[(3,3,3)]
l=Lift(5,4,F54);print('H',l.H,[l.info[b] for b in range(l.nb)],flush=True)
for b in range(l.nb):
    T=l.typ(b); print(b,l.info[b],T.tolist())
fn='cuts_4c5p.pkl'
with threadpool_limits(8):
    cuts=None
    for fi in map(float,sys.argv[2:]):
        t0=time.time()
        r=run(l,fi,rounds=int(sys.argv[1]),cuts=cuts,tol=1e-9)
        cuts=r[4]
        print('=== 1/f',fi,'t',r[0],'ncuts',len(cuts),'%.1fs'%(time.time()-t0),flush=True)
        pickle.dump((fi,r),open('res_4c5p_%g.pkl'%fi,'wb'))
