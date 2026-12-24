from lift2 import *
import time
for n,k,nc,lb in ((4,5,5,1),(5,5,4,1),(5,5,5,1),(6,5,4,0)):
    t0=time.time();a=np.array([x for t in forb(k,nc) for x in t],np.int32);print(n,k,nc,lb,'H=',L.build(n,nc,lb,ip(a),len(a)//3),'%.1fs'%(time.time()-t0),flush=True)
