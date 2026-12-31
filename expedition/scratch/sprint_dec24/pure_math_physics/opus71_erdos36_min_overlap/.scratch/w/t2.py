import sys,time
sys.argv=['x','0','100','3','h0_12.npy']
from ccp import *
F=np.load('h0_12.npy');fr=list(range(1,29))+[m+.5 for m in range(1,16)]
st=mom(F,[2]);print(st,flush=True)
t=time.time();print(ccp([2],False,100,fr,st,6)[0],time.time()-t,flush=True)
r=solve(fr,(0,0),(.3905,.3905),(0.,0.),100,300,nobox=True);print(r['val'],time.time()-t)
