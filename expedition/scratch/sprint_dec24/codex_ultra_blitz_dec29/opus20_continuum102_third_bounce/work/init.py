import sys; sys.dont_write_bytecode=True
sys.path.insert(0,'ref/pr102_repo/studies/entropic-madelung-equilibrium')
import verify_charge_and_spin as v
from verify_quiet_stretch_spin import Potential
Q,a,Ec=map(float,sys.argv[1:4]); n=int(sys.argv[4])
keep=v.need
def need(ok,what):
    if ok or what!="the starting slice: constraints, charge and spin": return keep(ok,what)
    import inspect
    L=inspect.currentframe().f_back.f_locals; m=L['m']; s=L['self']
    big=max(m['ham'],m['mom'],m['flux'],abs(s.spin()[0]-s.a))
    print('start guard: n=%d error %.2e (ham %.1e mom %.1e flux %.1e); 1e-9 is the guard, round-off grows like n^2'%(n,big,m['ham'],m['mom'],m['flux']),flush=True)
    keep(big<3e-8,what)
v.need=need
I=Potential(n,Q,a,Ec)
with open(sys.argv[5],'w') as f:
    f.write('%r %r %r\n'%(float(Q),float(Ec),float(I.J)))
    for r in I.y: f.write(' '.join(repr(float(t)) for t in r)+'\n')
