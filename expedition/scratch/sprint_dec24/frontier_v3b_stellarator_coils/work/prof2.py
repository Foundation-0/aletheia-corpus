import sys; sys.path.insert(0,'.')
from opt import *; import pickle, fast
a,o,x=pickle.load(open('ex_b4r2.pkl','rb'))
cs=[Fourier(6,64) for _ in range(4)]+[Ring(64)]*2; sf=[Surf(2,5,5),Surf(2,3,5)]; p=Problem(2,cs,sf,o)
r0,J0=p.residual(x); Problem.field=fast.field; r1,J1=p.residual(x); print('maxdiff',abs(r0-r1).max(),abs(J0-J1).max(),abs(J0).max())
t=time.time(); [p.residual(x) for _ in range(5)]; print('res+jac',(time.time()-t)/5)
t=time.time(); [p.residual(x,False) for _ in range(5)]; print('res',(time.time()-t)/5)

import cProfile,pstats
pr=cProfile.Profile(); pr.enable(); [p.residual(x) for _ in range(5)]; pr.disable(); pstats.Stats(pr).sort_stats('tottime').print_stats(12)
