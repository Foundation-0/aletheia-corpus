import os
os.environ.setdefault("OMP_NUM_THREADS","1")
import numpy as np, sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from sphi import lmfit
from laver import laver
L=laver(3)
T0=np.zeros((7,4,8))
for p in range(7):
    for j in range(4): T0[p,j,L[p+1][j+1]-1]=1
T0=T0[:,:,1:]
for r in (7,8,9):
    print("T0 rank",r,lmfit(T0,r,trials=10,seed=r),flush=True)
