import sys,json; sys.dont_write_bytecode=True
sys.path.insert(0,'ref/pr102_repo/studies/entropic-madelung-equilibrium')
from verify_quiet_stretch_spin import follow
r=follow((.9,.1,30.,400,.9,0,.01))[-1]
print({k:(r[k] if not hasattr(r[k],'tolist') else r[k].tolist()) for k in ('d','here','area','ham','steps')})
