from runpy import run_path
from time import time
t=time()
g=run_path("verify_fs03_caustics.py")
F,jac,stats=g["chart"]()
print(stats,time()-t)
g['cubic_at_infinity']()
print(g["scan"](),time()-t)
