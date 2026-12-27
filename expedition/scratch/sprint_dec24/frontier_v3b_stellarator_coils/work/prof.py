import sys; sys.path.insert(0,'.')
from opt import *; import pickle, cProfile, pstats
d=pickle.load(open('ex_b4b2.pkl','rb')); a,o,x=d
cs=[Fourier(6,64) for _ in range(4)]; sf=[Surf(2,5,5),Surf(2,3,5)]; p=Problem(2,cs,sf,o)
for _ in range(2): p.residual(x)
t=time.time(); [p.residual(x) for _ in range(5)]; print('res+jac',(time.time()-t)/5)
t=time.time(); [p.residual(x,False) for _ in range(5)]; print('res',(time.time()-t)/5)
r,J=p.residual(x); print(J.shape); t=time.time(); [J.T@J for _ in range(5)]; print('JTJ',(time.time()-t)/5)
A=J.T@J+1e-6*np.eye(p.n); t=time.time(); [sla.solve(A,r[:p.n],assume_a='pos') for _ in range(5)]; print('solve',(time.time()-t)/5)
pr=cProfile.Profile(); pr.enable(); [p.residual(x) for _ in range(5)]; pr.disable(); pstats.Stats(pr).sort_stats('tottime').print_stats(8)
