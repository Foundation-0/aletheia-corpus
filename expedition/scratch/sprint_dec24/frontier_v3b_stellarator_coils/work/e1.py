from lab import *
from multiprocessing import Pool
def job(a):
    k,nc,seed=a
    try:
        if k=='mod': p,x=start(nc,seed=seed); sweep(p,x,'dcs',[.3,.35,.4,.45],'m%d'%nc,cap=12)
        if k=='rng': p,x=start(nc,seed=seed); p,x=addrings(p,x,[(1.8,.3),(1.2,1.1)]); sweep(p,x,'dcs',[.3,.35,.4,.45],'mr%d'%nc,cap=12)
    except Exception as e: print(a,'ERR',repr(e),flush=True)
if __name__=='__main__':
    with Pool(6) as P: P.map(job,[('mod',4,0),('mod',3,0),('mod',2,0),('rng',4,0),('rng',3,0),('rng',2,0)],chunksize=1)
