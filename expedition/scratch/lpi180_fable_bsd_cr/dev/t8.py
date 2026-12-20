import sys, time
sys.path.insert(0, '.')
import verify_strong_bsd_cr as v
from fractions import Fraction as fr
for name, ai, gens in [("389a1", [0,1,1,-2,0], [(fr(-1),fr(1)),(fr(0),fr(0))]), ("5077a1",[0,0,1,-7,6],[(fr(-2), fr(3)), (fr(-1), fr(3)), (fr(0), fr(2))])]:
    E = v.EC(ai)
    for ell in (2,3,5,7,11,13):
        t=time.time(); res = v.saturated_at(E, gens, [], ell); print(name, ell, res, round(time.time()-t,2), flush=True)
