"""Exact checks for the relative scalar estimate (Section 7, Lemma rel-checks)."""
from fractions import Fraction as F
if not __debug__:raise RuntimeError("Enable assertions")

# Rows 1-6 of the staircase table: (e, f, D, B); S(v) = B + (v-D)_+ on [e, f].
ROWS=[(F(1,4),F(2,7),F(79,280),F(1,20)),(F(2,7),F(3,10),F(921,3080),F(3,56)),
      (F(3,10),F(1,3),F(67,220),F(3,55)),(F(1,3),F(2,5),F(23,60),F(1,12)),
      (F(2,5),F(3,7),F(59,140),F(1,10)),(F(3,7),F(1,2),F(37,84),F(3,28))]
for (e,f,D,B),(e2,f2,D2,B2) in zip(ROWS,ROWS[1:]):
 assert f==e2 and B+f-D==B2            # consecutive rows match
def S(v):
 for e,f,D,B in ROWS:
  if e<=v<=f:return B+max(F(0),v-D)
 raise ValueError(v)

# (a) Case 2, a <= 1/9: 2B0 - H1 at d = 1/3, 37/84, 1/2.
a=F(1,9)
B0=lambda d:max((60*d-11)/F(144),d-F(1,3))
for d,e in zip(map(F,['1/3','37/84','1/2']),map(F,['11/4536','347/766584','167/3564'])):
 H=((d+2*a/3)**2+(2*a/3)**2)/(2*(1+a-d))+a/9
 print('small',d,H,2*B0(d)-H)
 assert 2*B0(d)-H==e>0 and S(d)>=B0(d)

# (b) Case 3, a > 1/9: S(v) <= v/5 on [1/4, 5/16].
assert 1-F(11,27)/F(16,27)==F(5,16)
for v,sv,gap in [(F(1,4),F(1,20),F(0)),(F(2,7),F(3,56),F(1,280)),
                 (F(3,10),F(3,55),F(3,550)),(F(5,16),F(1,16),F(0))]:
 print('fifth',v,S(v),v/5-S(v))
 assert S(v)==sv and v/5-S(v)==gap>=0
# S is convex on [1/4,2/7], [2/7,3/10], [3/10,5/16] (constant, then slope 1):
# the corners 79/280, 921/3080, 67/220 lie inside these intervals.
for (lo,hi),D in zip([(F(1,4),F(2,7)),(F(2,7),F(3,10)),(F(3,10),F(5,16))],
                     [F(79,280),F(921,3080),F(67,220)]):
 assert lo<=D<=hi and S(D)<=D/5
# h_*(v) <= v/5 for 4v <= 1 (Proposition divisor-bound with h = 4) at v = 1/4.
v=F(1,4)
assert max((2*k*v-1)/(k*(k+1)) for k in range(1,200))<=v/5

# (c) Case 3: F + T <= 9d/5 - 3/10 - 7 tau/10 < 9d/5 - 79/135, and the gap to 2B0.
assert F(3,10)+F(7,10)*F(11,27)==F(79,135)
# 9d/5 - 3/10 - 7tau/10 with c = 1 - tau equals d - c/2 + (c-d)/5 + d - tau
for d,tau in [(F(2,5),F(1,3)),(F(1,2),F(5,12))]:
 c=1-tau
 assert d-c/2+(c-d)/5+d-tau==F(9,5)*d-F(3,10)-F(7,10)*tau
g=lambda d:2*B0(d)-(F(9,5)*d-F(79,135))
vals=[g(F(1,3)),g(F(37,84)),g(F(1,2))]
print('late',[str(x) for x in vals])
assert vals==[F(119,1080),F(5,756),F(1,54)]
assert (g(F(37,84))-g(F(1,3)))/(F(37,84)-F(1,3))==F(-29,30)
assert (g(F(1,2))-g(F(37,84)))/(F(1,2)-F(37,84))==F(1,5)
assert min(vals)==F(5,756)>0

# Worked example (rem:example-Z2): G = Z/2, nu = 1, d = 1/2, M = ([0,oo)x{0}) u ([c,oo)x{1}), 1/2 < c <= 1.
# Safe set J = ((1-c,oo)x{0}) u ((1,oo)x{1}); layers over H = {0}: X0=[0,oo), X1=[c,oo), Y0=(1-c,oo), Y1=(1,oo).
d=F(1,2); S12=F(1,6)
assert max(F(2*k*d-1)/(k*(k+1)) for k in range(1,200))==F(1,6)          # h_*(1/2)
assert max(S12,d*F(1,2),d/2)==F(1,4)                                     # budget B_{Z/2}(1;1/2)
for c in (F(3,5),F(2,3),F(3,4),F(1)):
 mM=d/2; mJ=(d-(1-c))/2                                                  # Haar measures up to time d
 L0,L1,V0,V1=d,max(F(0),d-c),d-(1-c),max(F(0),d-1)
 assert (L1,V1)==(0,0) and mJ>0
 score=(mM+mJ)/2
 assert score==c/4==(L0+L1+V0+V1)/4                                      # transfer (i), m = 1
 assert L0+V1<=max(L0,2*S12) and L1+V0<=max(L0,2*S12)                    # transfer (ii)
 if score>S12: assert L0>2*S12 and V1==0                                  # transfer (iii), B = R_H^+ = 1/6
 assert score<=d/2                                                       # relative divisor bound, K = {0}
assert F(1)/4==F(1,4)                                                    # equality at c = 1
print('example Z/2: score c/4, layers (1/2,0,c-1/2,0), R^+_{Z/2}(1;1/2) = 1/4 = budget')
