import sys; sys.path.insert(0,'.')
from core import FP
import time
t=time.time()
F=FP(256)
print(F.dec(F.LN2,60)); print(F.dec(F.PI,60)); print(F.dec(F.GAMMA,60))
print(F.dec(F.zeta(2),60)); print(F.dec(F.mul(F.PI,F.PI)//6,60))
print(F.dec(F.zeta(3),60)); print(F.dec(F.zeta3_apery(),60)); print(F.dec(F.zeta(5),60))
print(F.dec(F.exp(F.ONE),60)); print(F.dec(F.ln(F.fx(10)),60))
g=F.G_all(F.fx(1),3); print([F.dec(v,40) for v in g])
g=F.G_all(F.fx(50),5); print([F.dec(v,60) for v in g])
print(time.time()-t)
