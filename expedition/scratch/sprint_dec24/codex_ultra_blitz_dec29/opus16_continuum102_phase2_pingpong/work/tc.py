import sys,time; sys.path.insert(0,sys.argv[1]); import verify_phase2_polar as V
from decimal import Decimal as D
t=time.time(); V.c1(D('.5'),D('.3')); print('c1 %.5f'%(time.time()-t))
t=time.time(); print(V.critical_spin()); print('%.2f'%(time.time()-t))
