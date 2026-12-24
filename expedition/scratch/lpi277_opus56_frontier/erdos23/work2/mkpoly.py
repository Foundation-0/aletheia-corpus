import sys;sys.path.insert(0,'.')
from verify_erdos23 import *
from math import lcm
import verify_erdos23 as V
o=[]
for nm,j,n,l,h in (('CurveCLeft',0,4,Q(0),Q(1,2)),('CurveCRight',0,4,Q(1,2),Q(1)),('CurveB',1,9,Q(0),Q(1))):
    co=[comb(n,i)*x for i,x in enumerate(bernstein(lambda v:endpoints(l+(h-l)*v)[j],n))]
    m=lcm(*[x.denominator for x in co]);co=[int(x*m) for x in co]
    o.append(f"/-- Round 1 curve polynomial, integer Bernstein coefficients (scaled by {m}). -/\ndef co{nm} : List Int := {co}\ntheorem nonpos{nm} (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) : bern co{nm} x y ≤ 0 :=\n  bern_nonpos _ x y hx hy (by decide)\n")
def clr(a,b):
    m=lcm(Q(a).denominator,Q(b).denominator);return int(a*m),int(b*m)
m=Q(13,500);z=4*m;c=Q(17,20);rho=Q(9,10)
L=[((1-2*z)*(1-z),rho**3),((1-z)*Q(3,4)+4*c/9,2+c-2*rho),(((1-c)*z+c/2-4*m*(1-z))**2/(4*(1-2*m))+2*m*(1-z)**2,(2+c)*m),((1-c/2)**2/(4*(2-c)),(2+c)*m),(Q(3,2)*(Q(1,16)-m),z)]
o.append("/-- The five numerical comparisons of Theorem 3, denominators cleared. -/\ntheorem theorem3_numerics : "+' ∧ '.join('(%d : Int) < %d'%clr(a,b) for a,b in L)+" := by decide\n")
o.append("/-- Theorem B's threshold exceeds sixty times the Round 1 threshold `(7/500)^3`. -/\ntheorem threshold_gain : 60 * 7 ^ 3 * 6000 < (500 ^ 3 : Nat) := by decide\n")
open('work2/poly.lean','w').write('\n'.join(o))
