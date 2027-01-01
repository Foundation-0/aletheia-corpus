import sys; from running import *
L=float(sys.argv[1]); fl=float(sys.argv[2]); k=3.69e-3; T_=[math.log(q/3.1*k*10**11.276) for q in(2.8,4.3,10.8)]; EX=dict(L3=[math.log(k*10**11.276)]+T_,Ld=[math.log(1070.)]+T_)
y,C=withcov(L,**EX); print(*np.log(y)); print(*np.sqrt(np.diag(C)+fl**2))
