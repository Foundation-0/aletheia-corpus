"""Exact checks for the common endpoint and window comparisons in Section 6 and Appendix B.

Run with Python 3. No external dependencies. This verifies the indicated scalar
and combinatorial inequalities, not the measure theoretic arguments.

Map from the paper to the functions below (numbering of the current erdos361.aux):
  Lemma B.3 (lem:win-checks, Section B.7)
    (i)   corner values of U_k, U_l, max(1/(r(r+1)), D-1/r) <= B,
          ceil(2n/5) <= (3L+n)/(5n) for n = 10, 11          -> low(), large()
    (ii)  bracket combinations (Case 4 of Lemma B.2, initial
          ranges of B.3, Row 4 4[21]+[04], 2[21]+[13])         -> low(), starts()
    (iii) reduction of the six rows (Ls <= Lt_m, the excluded N,
          Row 4 with N = 4)                                    -> large(), reduction_row4()
    (iv)  linear identities and final combinations of Rows 2, 3
          and Rows 5, 6, the comparisons in Rows 2, 3           -> column_sums(), combinations(),
                                                                  row5_lipschitz(), row5_middle(),
                                                                  row5_outer(), row6_three()
  Remark B.1 (rem:certificate-example; Row 4, N = 3,
    20/3 <= a <= 23/3)                                        -> row4_three_example()
  Every other endpoint evaluation of Appendix B:
    Lemma B.2 (low corners), Cases 1-4 and n = 7             -> low_corners()
    B.3, Rows 1-3 (Row 1 with N = 2: ranges and side conditions,
      Row 2 with N = 2, t_6, t_9, upper ranges for N = 3,
      Row 3 with N = 4)                                      -> rows123_extra()
    B.4, Row 4 with N = 2                                    -> row4_two()
    B.4, Rows 5, 6 with N = 2 (upper range; Row 5, y <= F(c)) -> rows56_two()
    B.5, Row 4 with N = 3 on [23/4, 20/3]                    -> row4_three_ranges()
    B.5, Row 5 outer ranges (L = 420)                        -> row5_outer()
    B.5, Row 5 middle range, 35 <= a <= 107/3 (L = 280)      -> row5_middle()
    B.5, Row 6 with N = 3 (a <= 10; F(14) = F(16))          -> row6_three()
  The combinations of Row 1 with N = 2 on [98/3, 79/2], of Row 2 with N = 2 on
  [1485/4, 1238/3], of Rows 5, 6 with N = 2 below a0 and of Row 5 with y > F(c), and of
  Row 6 with N = 3 for a >= 11 and for F(14) < F(16) are checked only by
  check_certificates.py (their earlier forms were removed with the text that stated them).
    B.6, Row 6 with N = 4                                    -> row6_four()
Piecewise-affine convex bounds are evaluated at the endpoints of their range and at
every kink inside it; the functions after class Model re-derive each stated
inequality from the primitive inequalities named in the text (merges, anchors,
(Z1), (win-scale), (win-slice), (Z2), (Z4), centre, Lipschitz) as exact linear
identities over the unknown values of F.
"""
if not __debug__:
    raise RuntimeError("Enable assertions (do not run with -O).")

from fractions import Fraction as Q
from math import ceil, floor

def stair(k, t):
    return sum(max(0, min(t,Q(j,k))-Q(j,k+1)) for j in range(1,k+1))

def corner(e, f, d, b, k, ell):
    assert e <= d <= f and stair(k,e) == b
    assert stair(ell,d) == b and stair(ell,f) == b+f-d
    r = ceil(1/d)
    assert max(Q(1,r*(r+1)),d-Q(1,r))<= b

def group(L,D,B,lo,hi,rows):
    """Each row [number of copies, string of window multiplicities]."""
    assert lo<=hi
    n=len(rows[0][1])
    coeff = [0]*n
    times=0
    for mult,s in rows:
        assert len(s)==n
        assert sum(int(s[i])*(D-i*lo) for i in range(n))<=L+lo,(L,D,B,lo,hi,s)
        for i in range(n):
            coeff[i]+=int(s[i])*mult
        times+=mult
    assert len(set(coeff))==1 and times*hi<=coeff[0]*B,(L,D,B,lo,hi,coeff,times)

def low():
    # Cases n>=12 use the symbolic estimate in the text.
    for n in range(7,12):
        L=(n-1)*(n-2)
        corner(Q(1,n-2),Q(1,n-3),Q(n,L),Q(1,L),n-2,n-3)
        if n>=10: assert ceil(Q(2*n,5))<=Q(3*L+n,5*n)
    for n,x,y,u,v in [
        (7,Q(5,2),Q(8,3),[(6,"32"),(1,"06")],[(2,"41"),(1,"06")]),
        (8,Q(16,5),Q(10,3),[(4,"42"),(1,"08")],[(1,"26"),(1,"51")]),
        (9,Q(16,5),Q(11,3),[(1,"43"),(1,"34")],[(1,"44")])]:
        group((n-1)*(n-2),n,1,Q(n,3),x,u)
        group((n-1)*(n-2),n,1,x,y,v)

def large():
    for L,D,B,e,f,k,ell,m,n1,n2 in [
            (280,79,14,70,80,4,7,5,3,5),
            (3080,921,165,880,924,7,10,9,4,5),
            (220,67,12,66,Q(220,3),10,3,10,5,5),
            (60,23,5,20,24,3,5,4,4,5),
            (140,59,14,56,60,5,7,6,4,6),
            (84,37,9,36,42,7,2,7,5,7)]:
        corner(Q(e,L),Q(f,L),Q(D,L),Q(B,L),k,ell)
        p=L//D
        s=L-p*D
        assert s<=Q((m+3)*L,(m+1)*(m+2))
        for n in range(n1,n2+1):
            slack=p*(p-Q(p-1,n))*B-p*D+Q(L,2)
            if L==60 and n==4:
                for A in [Q(23,5),Q(14,3),Q(23,4)]:
                    assert A/4+max(14-3*A,0)<=slack
            elif n<n2: assert max(0,s-Q(p*D,n+1))<=slack
            else: assert Q(L,(m+1)*(m+2))<=slack

def starts():
    for L,D,B in [(280,79,14),(3080,921,165),(220,67,12)]:
        group(L,D,B,Q(D,3),2*B,[(1,'22')])
        if D==79:
            # Row 1: 3[31]+[06] on [2B, 11B/5]. (The line 4[23]+[40] on [154/5, 98/3], where
            # [40] has right side 36, is checked by check_certificates.py.)
            group(L,D,B,2*B,Q(11*B,5),[(3,'31'),(1,'06')])
            continue
        group(L,D,B,2*B,Q(11*B,5),[(3,'31'),(2,'14')])
        group(L,D,B,Q(11*B,5),Q(9*B,4),[(3,'31'),(1,'06')])
        group(L,D,B,Q(D,4),Q(14*B,9),[(7,'220'),(2,'007')])
        if D==921:
            group(L,D,B,Q(14*B,9),Q(5*B,3),[(5,'212'),(1,'050')])
            continue
        group(L,D,B,Q(14*B,9),Q(8*B,5),[(4,'220'),(1,'008')])
        group(L,D,B,Q(8*B,5),Q(5*B,3),[(5,'212'),(1,'050')])
    group(60,23,5,Q(23,3),8,[(4,'21'),(1,'04')])
    group(60,23,5,8,Q(25,3),[(2,'21'),(1,'13')])


def column_sums():
    from fractions import Fraction as Q

    # Each affine identity is tested at the origin and all standard basis vectors.
    for index in range(-1, 21):
        vec = [int(i == index) for i in range(21)]
        x, y, z, a, b, h, u, J = vec[:8]
        G = [0, 0, *vec[8:13], *vec[20:21]]
        H = [x+y+z, *vec[13:20]]
        P, A = H[0], G[2]

        def mix(*cols):
            return sum(c*(H[j]-H[j-1]-w-G[j+i]+G[j+i-1])
                       for i, (w, col) in enumerate(zip([x, y, z], cols))
                       for j, c in enumerate(col, 1))

        # Three windows, D=921. Both ways of choosing the last two columns.
        assert mix([0, 1, 3, 3, 3, 3, 3], [2, 2], [1]) == (
            3*(H[7]-P)-16*x-4*y-z-3*G[7]-3*(G[3]-A))
        assert mix([], [0, 0, 0, 1, 1, 1], [2, 2, 1]) == (
            H[2]-G[5]+H[6]-G[7]-2*P-3*y-5*z+2*A)
        assert mix([], [0, 0, 0, 1, 2, 2], [3, 3, 2, 1]) == (
            H[2]-G[6]+2*(H[6]-G[7])-3*P-5*y-9*z+3*A)
        g = 921-a-P-2*z+3*b
        four = [3*x+A+2*b-z-297, 7*y+z-2*a-A+P+3*(z-b),
                2*P+3*y+5*z-2*A-921+3*a-g,
                3*P+5*y+9*z-3*A-2*a+619-2*g]
        assert sum(c*r for c, r in zip([57, 16, 8, 7], four)) == (
            246*P-40590-13*(z-28)-4*(z-A))
        assert (16*x+4*y+z+3*(P+3*z-3*b)+3*(3*b-3)+3*P-2763
                + 3*(4*y+2*z-a)) == 22*P-2763-3*a-9

        # Three windows, D=67.
        assert mix([0, 0, 1, 1, 1, 1, 1], [0, 1]) == (
            H[7]-H[1]-5*x-y-G[7]-G[3]+2*A)
        assert P+2*a-47+5*x+y-67-2*A+2*(A+2*z+y+z)+2*y == 6*P+z+2*a-114

        # Two windows. The shared moving lower endpoint is s=L-2D-2a.
        z = 0
        P = H[0] = x+y
        assert mix([], [1]*5) == H[5]-P-5*y-G[6]
        assert 3*(8*P-4*y-302-2*a)+2*(P+6*y-921+a) == 2*(13*P-1374-2*a)
        assert 4*(8*P-3*y-302-2*a-b)+2*(P+6*y-921+a) == 34*P-3050-6*a-4*b

        # Two windows, D=67.
        R = h-2*u  # the value of R below does not matter once h is eliminated
        assert mix([0, 0, 0, 1, 1], [0, 0, 1]) == (
            H[5]-H[2]-2*x-y-G[4]-G[5]+2*G[3])
        assert (2*(6*P-3*y-3*a)+2*(P+u)+G[3]-A+P+y+A-1-h
                == 15*P-5*y-R+G[3]-6*a-1)
        R = G[4]
        assert 4*P+5*y+2*R+J-177+4*a-G[3]+15*P-5*y-R+G[3]-6*a-1 == (
            19*P+R+J-178-2*a)
        assert (4*P+5*y+2*R+J-177+4*a-G[3]+6*P+G[3]+2*(3*P-y-A-24)-91
                == 16*P+3*y+J+2*(R-A)-316+4*a)
        assert (16*P+3*y+3*P-y-A-24-A-2*y+2*a-43-316+4*a
                == 19*P-2*A-383+6*a)
        assert 3*(19*P+A-178-2*a)+19*P-2*A-383+6*a+12*P-139-A == 88*P-1056

    for a in (275, 285):
        assert 2763-6*a <= 3080-7*a and 2159-7*a <= a
        assert 336+a >= 614-3 and 510+307 <= 3*a and 4*921+2*921-8*a <= 3080+a
        assert 336 <= 921-2*a <= 510 and 2159-6*a <= 510
        assert 4*a-604 <= 2*a and 6*a-604 >= 1020 and 8*a >= 2159
        assert 2763+3*a+9 < 22*165
    for a in (20, Q(62, 3)):
        assert 3*a <= 66 and 67+a >= 87 and 220-7*a >= 134-3*a
        assert 153-7*a <= a and 4*67-2*a <= 220+a and 7*12+3*a/2 >= 114
    for a in (Q(1485, 4), Q(743, 2), Q(1525, 4), 385, Q(1238, 3)):
        Y, s, t = 921-a, 1238-2*a, 3*a-604
        assert a <= s <= t and Y+t == 317+2*a and (t <= Y) == (a <= Q(1525, 4))
        assert 5*a <= 2159 <= 6*a and 3*921+Y <= 3080+a
        assert s-440 <= 440-a
        assert 2*min(55+max(0, s-495), 440-a, s-a) <= 495-a
        if a <= Q(1525, 4):
            assert 2748+4*a <= 4273 < 26*165
        else:
            assert 3*(440-a)+(1238-3*a) == 2558-6*a and 3050+6*a+2558-6*a == 5608 < 34*165
    for a in (27, Q(86, 3)):
        Y, s = 67-a, 86-2*a
        assert 3*67+Y <= 220+a and a <= s <= Y
        assert s-Q(220, 7) <= Q(220, 7)-a <= (36-a)/2
        assert 19+3*a >= 100 and 201-4*a >= 2*s+a and 3*a >= 134-2*a
        assert a <= 33 <= Y and 220-4*a >= 134-a and 220-5*a >= 134-2*a
        assert 5*a <= 153 <= 6*a


def combinations():
    for index in range(15):
        P,q,r,v,u,X,M,K,J,a,R,T,t,Z=[int(i==index) for i in range(14)]
        rows=[14*P+10*q+8*r+8*v+2*u+2*X+5*M-4*K-3*J-41*a+788,
              4*P-2*(q+r)+R-78-2*T-M,
              2*P+2*r+v-u+Z-2*t-112+2*a-M-K,
              9*T-7*t+4*R-Z+2*J-3*K-80+2*a-2*X,
              P+t+K-v-R-158+4*a,
              T+J+M-K-u-44+a]
        assert sum(c*row for c,row in zip((1,5,1,1,9,1),rows))==45*P-1260
        p=P-q-r
        assert 5*(3*P+2*r)+4*(5*P-3*p-r)+6*(2*P+2*p-r)==47*P
        S,C,U=R,T,X
        assert (5*(2*P+r-t-16+a-J)+P+2*t-S-C+2*J+q+r-63+3*a-2*U
                +2*(2*S+t-C+P-7*a+54-3*U)+3*(2*P-S+C+q-37+2*a-U)+t-P
               )==18*P+4*q+6*r-146-3*J-11*U

# Linear forms over symbols (exact Fractions). Used for the five merged inequalities
# of row5_lipschitz(), the worked certificate row4_three_example(), and the
# re-derived inequalities of Model and the functions after it.
class Lin:
    def __init__(self,d=None): self.d={k:Q(v) for k,v in (d or {}).items() if v}
    def __add__(self,o):
        o=aslin(o);d=self.d.copy()
        for k,v in o.d.items(): d[k]=d.get(k,Q(0))+v
        return Lin(d)
    __radd__=__add__
    def __neg__(self): return self*(-1)
    def __sub__(self,o): return self+-aslin(o)
    def __rsub__(self,o): return aslin(o)+-self
    def __mul__(self,c): return Lin({k:v*Q(c) for k,v in self.d.items()})
    __rmul__=__mul__
    def __truediv__(self,c): return self* (1/Q(c))
    def __eq__(self,o): return self.d==aslin(o).d
    def __repr__(self): return repr(self.d)

def aslin(o): return o if isinstance(o,Lin) else Lin({'1':Q(o)})
def var(s): return Lin({s:1})

def row5_lipschitz():
    """Row 5, middle range with a <= 35 (units L = 280), i.e. 51 <= a <= 105/2 in units L = 420:
    the five merges, the clock-2a inequality, the weighted sum 3P + 2F(243-2a) + 2F(486-6a)
    <= 453 - 4a, and the Lipschitz bound P - F(486-6a) <= (6a-309)_+, giving
    7P <= 387 - 2a + 2(6a-309)_+ <= 294 = 7B (Appendix B)."""
    lo,hi=Q(51),Q(105,2);L=Q(420);a=var('a')
    def time(t): return tuple(map(Q,t))
    def vals(t): return [t[0]+t[1]*x for x in (lo,hi)]
    def add(u,v): return (u[0]+v[0],u[1]+v[1])
    def sub(u,v): return (u[0]-v[0],u[1]-v[1])
    def F(t):
        c,k=time(t)
        if max(vals((c,k-1)))<=0: return aslin(0) # time <= minimum a
        if min(vals((c-L,k)))>=0: return aslin(c-L/2)+k*a
        if min(vals((c-L/2,k)))>=0: return aslin(c-L/2)+k*a+F((L-c,-k))
        if (c,k)==(177,0): return var('P')
        return var(('F',c,k))
    def W(t,k=1): return F(t)-F(sub(t,(0,k)))
    def merge(u,v,k=1):
        assert min(vals(u))>=0 and min(vals(v))>=0
        z=add(u,v)
        assert max(vals(sub(z,(L,k))))<=0
        return W(u,k)+W(v,k)-W(z,k)
    P0=F((177,0));A=F((243,-2));B=F((486,-6));C=F((-66,5))
    D=F((243,-3));E=F((-66,4));G=F((243,-1));T=F((-66,3))
    # Each row is (left side) - (right side) <= 0.
    rows=[A+B-C-276+5*a,
          P0+D+E-T-G-a+33,
          D+G+C-A-E-a,
          P0+T+A-D-G-a+33,
          E+G-D-T-a,
          P0-A-a+33]
    pairs=[((243,-3),(243,-2)),((243,-3),(-66,4)),
           ((243,-3),(243,-1)),((-66,3),(243,-2)),((243,-2),(-66,4))]
    for i,(u,v) in enumerate(pairs): assert merge(u,v)==rows[i],(i,merge(u,v),rows[i])
    assert merge((-66,2),(243,0),2)==2*rows[5]
    # The terms F(243-4a) and F(2a-66) vanish on the whole range.
    assert F((243,-4))==aslin(0) and F((-66,2))==aslin(0)
    # Weights 2,1,2,2,1 cancel all F(ia-66), F(243-a), F(243-3a).
    five=sum((w*r for w,r in zip([2,1,2,2,1],rows[:5])),aslin(0))
    assert five==3*P0+2*A+2*B-453+4*a, five
    # Adding twice P <= F(243-2a) + a - 33.
    assert five+2*rows[5]==5*P0+2*B-387+2*a
    # Lipschitz step: P - F(486-6a) <= (177 - (486-6a))_+ = (6a-309)_+, with the
    # kink of the right side at a = 103/2 inside the range.
    assert 177-(486-6*Q(103,2))==0 and lo<Q(103,2)<hi
    def bound(t): return 387-2*t+2*max(Q(0),6*t-309)
    got=[bound(t) for t in (lo,Q(103,2),hi)]
    assert got==[285,284,294],got
    # bound is convex and piecewise affine (affine on [51,103/2] and [103/2,105/2]),
    # so its maximum on the range is at an endpoint.
    assert max(got)<=7*42
    print('Row 5, 51 <= a <= 105/2 (units L = 420): five merges with weights 2,1,2,2,1,',
          'the clock-2a bound and the Lipschitz step give 7P <= 387-2a+2(6a-309)_+; values',
          ', '.join(map(str,got)), 'at a = 51, 103/2, 105/2, all <= 294 = 7B.')


def row4_three_example():
    """Remark B.1 (rem:certificate-example, the worked certificate at the start of
    Appendix B): Row 4, N = 3, 20/3 <= a <= 23/3 (units L = 60, D = 23, B = 5). Inequalities (1)-(8) with weights
    1,1,1,1,1,1,1,1/2 give 4P <= phi(a) = 16 + (14-2a)_+ + a/2, and phi = 20, 39/2, 119/6
    at a = 20/3, 7, 23/3."""
    L,D,B=60,23,5
    lo,hi,kink=Q(20,3),Q(23,3),Q(7)
    # Side conditions, at the endpoints (all are monotone in a).
    for x in (lo,hi):
        Y,Z=D-x,D-2*x
        assert Z-x<=x               # F(Z-a) = 0, so r = F(Z) and P = p+q+r
        assert x<=Z                 # (5): eq. (win-scale) on [a,Z]
        assert 2*D<=L+x             # (1)-(4): every merge has u+v <= 46 <= L+a
        assert max(x,4*Y-L)==x      # (8): the bracket [040] reads 4q <= a
        assert 46-4*x==2*Z          # telescoping F(46) = sum_j W(46-ja) + F(2Z)
    assert 46-Q(L,2)==16 and L-46==14   # (6): reflection F(46) = 16 + F(14)
    assert 14-2*kink==0 and lo<kink<hi  # kink of (14-2a)_+
    # The linear identity: unknowns are p,q,r, the windows W(46-ja), F(2a), F(2Z),
    # F(14), F(46); each row is (left side) - (right side) <= 0 (or = 0 for (6)).
    p,q,r=var('p'),var('q'),var('r');P=p+q+r
    Wj=[var(('W',j)) for j in range(4)]
    F2a,F2Z,F14,F46=var('F2a'),var('F2Z'),var('F14'),var('F46')
    plus=var('(14-2a)_+');a=var('a')
    rows=[2*p-Wj[0], p+q-Wj[1], p+r-Wj[2], q+r-Wj[3],
          2*r+F2a-F2Z, F46-16-F14, F14-F2a-plus, 4*q-a]
    weights=[1,1,1,1,1,1,1,Q(1,2)]
    total=sum((w*x for w,x in zip(weights,rows)),aslin(0))
    # Telescoping identity F(46) = W(46)+W(46-a)+W(46-2a)+W(46-3a)+F(2Z).
    total=total+(sum(Wj,aslin(0))+F2Z-F46)
    assert total==4*P-16-plus-a/2,total
    def phi(x): return 16+max(Q(0),14-2*x)+x/2
    got=[phi(x) for x in (lo,kink,hi)]
    assert got==[20,Q(39,2),Q(119,6)],got
    # phi is convex and piecewise affine with its only kink at a = 7.
    assert max(got)<=4*B
    print('Row 4, N = 3, 20/3 <= a <= 23/3 (worked certificate, units L = 60): weights',
          '1,1,1,1,1,1,1,1/2 give 4P <= 16+(14-2a)_++a/2; values',
          ', '.join(map(str,got)),'at a = 20/3, 7, 23/3, all <= 20 = 4B.')


# ---------------------------------------------------------------------------
# Every other endpoint evaluation of Appendix B.
#
# A time is a pair (c, k) standing for c + k*a; a plain number c is (c, 0).
# Model(L, lo, hi) works on a range lo <= a <= hi (units L). Its F(t) is 0 if
# t <= a on the whole range, a symbol if t <= L/2 somewhere on the range, and is
# reflected, F(t) = t - L/2 + F(L - t), if t >= L/2 on the whole range. Every
# time comparison needed by a step is affine in a and is asserted at lo and hi.
# The primitives return (left side) - (right side) of one inequality "<= 0" of
# Section 6 or Appendix B as a Lin over the symbols F(.), 'a' and '1'; a stated
# inequality is confirmed by asserting that the weighted sum of the primitives
# is exactly (stated left side) - (stated right side).
# ---------------------------------------------------------------------------

def T(t): return (Q(t[0]),Q(t[1])) if isinstance(t,tuple) else (Q(t),Q(0))
def tadd(*ts): return (sum(T(t)[0] for t in ts),sum(T(t)[1] for t in ts))
def tsub(s,t): return (T(s)[0]-T(t)[0],T(s)[1]-T(t)[1])
def tmul(n,t): return (n*T(t)[0],n*T(t)[1])
def tlin(t): return aslin(T(t)[0])+T(t)[1]*var('a')
def at(l,x):
    """Value at a = x of a Lin in 'a' and '1' only."""
    assert set(l.d)<={'1','a'},l
    return l.d.get('1',Q(0))+l.d.get('a',Q(0))*Q(x)
def pos(x): return max(Q(0),Q(x))

class Model:
    def __init__(m,L,lo,hi):
        m.L,m.lo,m.hi=Q(L),Q(lo),Q(hi); assert m.lo<m.hi
    def ev(m,t): c,k=T(t); return (c+k*m.lo,c+k*m.hi)
    def le(m,s,t): assert min(m.ev(tsub(t,s)))>=0,('order',s,t,m.lo,m.hi)
    def sign(m,t):
        e=m.ev(t)
        if min(e)>=0: return 1
        assert max(e)<=0,('sign changes',t,m.lo,m.hi); return -1
    def F(m,t):
        c,k=T(t);L=m.L
        if max(m.ev((c,k-1)))<=0: return aslin(0)
        if min(m.ev((c-L/2,k)))>=0 and (c,k)!=(L/2,0):
            return tlin((c-L/2,k))+m.F((L-c,-k))
        return var('F(%s%s%sa)'%(c,'+' if k>=0 else '-',abs(k)))
    def W(m,t,k=1): c,j=T(t); return m.F((c,j))-m.F((c,j-k))
    def pos(m,t): return tlin(t) if m.sign(t)>0 else aslin(0)
    def merge(m,u,v,k=1):
        """W_{ka}(u) + W_{ka}(v) <= W_{ka}(u+v), u, v >= 0, u+v <= L+ka."""
        m.le(0,u);m.le(0,v);m.le(tadd(u,v),(m.L,k))
        return m.W(u,k)+m.W(v,k)-m.W(tadd(u,v),k)
    def wmono(m,x,y,k=1):
        """W_{ka} is nondecreasing."""
        m.le(x,y); return m.W(x,k)-m.W(y,k)
    def z1(m,ts,k=1):
        """(Z1): sum W_{ka}(t_i) <= max(ka, sum t_i - L), the max decided on the range."""
        for t in ts: m.le(0,t)
        tot=tadd(*ts)
        rhs=(0,k) if m.sign(tsub((m.L,k),tot))>0 else tsub(tot,m.L)
        return sum((m.W(t,k) for t in ts),aslin(0))-tlin(rhs)
    def slice(m,*ivs):
        """(win-slice) for the intervals [x,y] (the time condition is in the text)."""
        for x,y in ivs: m.le(x,y)
        xs=tadd(*[x for x,y in ivs]);ys=tadd(*[y for x,y in ivs])
        return sum((m.F(y)-m.F(x) for x,y in ivs),aslin(0))-(m.F(ys)-m.F(xs))
    def anchor(m,r,r2,u,v): return m.slice(((0,r),u),((0,r2),v))
    def scale(m,n,x,y,j=0):
        """(win-scale): n(F(y)-F(x)) <= F(ny+ja) - F(nx+ja)."""
        m.le(x,y)
        return n*(m.F(y)-m.F(x))-(m.F(tadd(tmul(n,y),(0,j)))-m.F(tadd(tmul(n,x),(0,j))))
    def lip(m,x,y): m.le(x,y); return m.F(y)-m.F(x)-tlin(tsub(y,x))
    def mono(m,x,y): m.le(x,y); return m.F(x)-m.F(y)
    def center(m,u,v,c):
        """Centre bound: F(v)-F(u) <= max(c-u, v-c)."""
        m.le(u,v);d1,d2=tsub(c,u),tsub(v,c)
        return m.F(v)-m.F(u)-tlin(d1 if m.sign(tsub(d1,d2))>0 else d2)
    def avg(m,p,N,x,u):
        """(Z2): p(p-(p-1)/N) F(x) <= F(px) - F(pu) + pF(u), N a <= x <= (N+1)a,
        a <= u <= x-(N-1)a, px <= L."""
        m.le((0,N),x);m.le(x,(0,N+1));m.le((0,1),u);m.le(u,tsub(x,(0,N-1)));m.le(tmul(p,x),m.L)
        return p*(p-Q(p-1,N))*m.F(x)-(m.F(tmul(p,x))-m.F(tmul(p,u))+p*m.F(u))
    def z4(m,k,j,D,e):
        """(Z4): 2P+(k-j-1)w0+jw1 <= D-a+((k+1)a-h)_+ +(h-e-(j+1)a)_+, ka <= h = L-D."""
        h=m.L-D;m.le((0,k),h);assert 0<=j<k
        return (2*m.F(D)+(k-j-1)*m.W(D)+j*m.W((D,-1))
                -(tlin((D,-1))+m.pos((-h,k+1))+m.pos((h-e,-(j+1)))))
    def comb(m,pairs,target,what):
        tot=sum((Q(w)*r for w,r in pairs),aslin(0))
        assert tot==target,(what,m.lo,m.hi,tot-target)


def low_corners():
    """Lemma B.2 (the low corners, B.1): the arithmetic of Cases 1-4 and the final
    combination for n = 7, 8/3 <= A <= 3 (units L = 30)."""
    # Case 1 (N >= 3, p = n-3 >= 4, L = (p+1)(p+2)): identities of degree <= 2 in p,
    # so checking them at more than three values of p proves them.
    for p in range(4,40):
        n=p+3;L=(n-1)*(n-2);Tp=Q(p*(p+1),2)
        assert L-p*n==2 and Q(L,2)-2==Tp+p-1
        for N in range(3,30):
            assert p*(p-Q(p-1,N))==Tp+p*(p-1)*(Q(1,2)-Q(1,N))
    # pA < 2 gives N+1 > np/2 >= 14 (n = p+3 >= 7) and then 1/2-1/N >= 3/7;
    # (3/7)p(p-1) - (p+1) = (3p^2-10p-7)/7 is increasing for p >= 2 and >= 1/7 at p = 4.
    assert Q(7*4,2)==14 and Q(1,2)-Q(1,14)==Q(3,7) and Q(3,7)*4*3-5==Q(1,7)
    # p(1/2-1/N) >= 1 unless (N,p) = (3,4), (3,5), where T_p+p(p-1)(1/2-1/N) falls short
    # of T_p+p-1 by 1, 2/3; p(1/2-1/N) is increasing in p and N.
    assert 6*(Q(1,2)-Q(1,4))>=1 and 4*(Q(1,2)-Q(1,4))>=1 and 4*(Q(1,2)-Q(1,3))<1
    for p,short in [(4,1),(5,Q(2,3))]:
        assert (p-1)-p*(p-1)*(Q(1,2)-Q(1,3))==short and 2*p>p+3
    # n = 7, N = 3, 7/4 < A < 2: [222] reads 2H <= max(A, 12-6A) = A.
    for A in (Q(7,4),2):
        assert 2*7+2*(7-A)+2*(7-2*A)-30==12-6*A<=A
    # Case 2 (p = n-4): identities of degree <= 2 in n; 4A >= 2n-A iff 5A >= 2n.
    for n in range(8,60):
        p=n-4;L=(n-1)*(n-2);Tp=Q(p*(p+1),2)
        assert L-p*n==n+2 and Q(L,2)-(n+2)==Tp+n-7 and p*(p-Q(p-1,2))==Tp
        assert p*n<=L and 2*n<=L+Q(2*n,3)  # merge (n, n-A), A > n/3
    # Case 3: (n+2)/3 <= 2n/5 iff n >= 10; for n >= 12, 5q <= 2n+4 and
    # 3L+n-n(2n+4) = n(n-12)+6 (n = 10, 11 are in low()).
    for n in range(10,80):
        L=(n-1)*(n-2);q=ceil(Q(2*n,5))
        assert Q(n+2,3)<=Q(2*n,5)
        if n>=12: assert 5*q<=2*n+4 and 3*L+n-n*(2*n+4)==n*(n-12)+6>0
        assert 5*q*n<=3*L+n  # hence 2qn-L <= (q+1)n/3
    # Case 4: max((n+2)/3, 2n/5) = 11/3, 10/3, 3 for n = 9, 8, 7.
    assert [max(Q(n+2,3),Q(2*n,5)) for n in (9,8,7)]==[Q(11,3),Q(10,3),3]
    # n = 7, 8/3 <= A <= 3, units L = 30: 6H <= 6 - T + 2P and 3H + 2P <= 6 + T - 3H.
    m=Model(30,Q(8,3),3)
    H,P4,Tw=m.F(7),m.F(4),m.W(8)
    m.comb([(1,m.avg(3,2,7,4)),(1,m.mono(9,(12,-1))),(1,m.merge(8,4))],
           6*H-6+Tw-2*P4,'n=7 first')
    m.comb([(2,m.slice(((0,1),4),((0,1),(7,-1)))),(3,m.mono((8,-1),(0,2))),
            (1,m.scale(2,8,(11,-1))),(1,m.merge(7,7)),(1,m.merge(14,8)),
            (1,m.merge(7,(7,-1))),(1,m.merge((14,-1),8)),(1,m.avg(2,2,7,(0,1)))],
           6*H+2*P4-6-Tw,'n=7 second')
    print('Lemma B.2: Cases 1-4 arithmetic; n = 7, 8/3 <= A <= 3: the two bounds add',
          'to 12H <= 12.')


def reduction_row4():
    """B.2, Row 4 with N = 4 (units L = 60): D = 23, B = 5, p = 2, Ls = 14, the slack 3/2."""
    L,D,B=60,23,5
    assert L//D==2 and L-2*D==14 and 4*14<L
    assert 2*(2-Q(1,4))*B-2*D+Q(L,2)==Q(3,2)
    vals=[A/4+pos(14-3*A) for A in (Q(23,5),Q(14,3),Q(23,4))]
    assert vals==[Q(27,20),Q(7,6),Q(23,16)] and max(vals)<=Q(3,2)
    print('Reduction, Row 4, N = 4: slack 2(2-1/4)5-46+30 = 3/2; A/4+(14-3A)_+ =',
          ', '.join(map(str,vals)),'at A = 23/5, 14/3, 23/4.')


def rows123_extra():
    """B.3 (Rows 1-3): the endpoint evaluations not in starts()/column_sums()."""
    def tm(m): return Q(m+3,(m+1)*(m+2)),Q(1,(m+1)*(m+2))  # t_m, B_m
    # Row 1, N = 2 (L, D, B) = (280, 79, 14): the ranges and side conditions stated in the
    # text; the combinations (tables pw-r1-n2, lp-r1-n2-3..5) are checked by check_certificates.py.
    L,D,B=280,79,14
    assert Q(11*B,5)==Q(154,5) and 36+4*Q(98,3)==Q(500,3)<12*B and 4*Q(154,5)==Q(616,5)<9*B
    assert 4*D-L==36 and 194-5*Q(98,3)<=Q(98,3) and 7*D-L==273 and 5*Q(67,2)<=L-D<=6*Q(67,2)
    assert 168*B==2352 and 56*B==784 and [553-a for a in (36,Q(79,2))]==[517,Q(1027,2)] and 517<37*B
    # Rows 2, 3: 2B >= 2D - L/2 (= 302, 24) and the ranges of the N = 2 argument.
    for L,D,B,lo,hi,C in [(3080,921,165,Q(1485,4),Q(1238,3),302),(220,67,12,27,Q(86,3),24)]:
        assert 2*D-Q(L,2)==C<=2*B and Q(9*B,4)==lo and Q(L-2*D,3)==hi
        assert L-2*D-2*lo>=lo and Q(D,3)<lo<hi<Q(D,2)
    assert tm(6)[0]*3080==495 and tm(6)[1]*3080==55 and tm(9)[0]*3080==336 and tm(9)[1]*3080==28
    # Row 2, N = 2: the three pieces of 2b and the final comparisons.
    for a in (Q(1485,4),Q(743,2),385,Q(1238,3)):
        s=1238-2*a
        b2=2*min(55+pos(s-495),440-a,s-a)
        if a<=Q(743,2): assert b2<=1596-4*a
        elif a<=385: assert b2<=110
        else: assert b2<=880-2*a
    assert 2748+4*Q(1525,4)==4273<26*165 and 5608<34*165
    # Upper range for N = 3: coefficient 3(3-2/3) = 7, 8P <= 4D - L/2 - 3a + F(L-3D).
    assert 3*(3-Q(2,3))==7
    assert 3080-3*921==317<2*285 and 10*317<=3080+285 and 4*921-1540==2144
    assert 2144-Q(29,10)*285<8*165                     # decreasing in a
    assert 220-3*67==19<=Q(62,3) and 4*67-110==158 and 158-3*Q(62,3)==96==8*12
    # Row 2, N = 3, 275 <= a <= 285.
    for a in (275,285):
        assert 921-3*a<=a and (921-2*a in (351,371)) and 921<=4*a and 614-a<=510
        assert 3*921+614-3080==297 and a<=297
    assert 3*307==921 and 3*340==1020 and 22*165==3630 and 246*165==40590
    # Row 3, N = 4, 67/5 < a <= 67/4.
    assert 3*67-220<=Q(67,5) and 4*(67-Q(67,5))-220<=Q(67,5)  # [3000], [0400] give <= a
    assert Q(7,12)*Q(67,4)<10 and 12-10==2 and 3*(3-Q(2,4))==Q(15,2)
    assert 3*67-110==91 and 19<=2*Q(67,5) and 67-2*Q(67,5)<=3*Q(67,5) and 91-1<=Q(15,2)*12
    # Row 3, N = 3 and N = 2: reflections and the final constants.
    assert 133-110==23 and 220-66==154 and 66-110==-44 and 201-110==91 and 7*12==84 and 88*12==1056
    print('Rows 1-3: Row 1 (N = 2) ranges and side conditions;',
          'Rows 2, 3: 2B >= 302, 24, t_6, t_9, the N = 3 upper ranges, Row 3 with N = 4.')


def row4_two():
    """B.4, Row 4, N = 2 (units L = 60, D = 23, B = 5, e = 20)."""
    L,D,B,e=60,23,5,20
    pts=[Q(25,3),Q(17,2),Q(37,4),Q(75,8)]           # endpoints and the kinks 17/2, 37/4
    for lo,hi in zip(pts,pts[1:]):
        m=Model(L,lo,hi)
        m.comb([(1,m.z4(3,1,D,e))],3*m.F(D)-(tlin((23,-1))+m.pos((-37,4))+m.pos((17,-2))),
               'Row 4 (Z4) (3,1)')
    vals=[23-a+pos(4*a-37)+pos(17-2*a) for a in pts]
    assert vals==[15,Q(29,2),Q(55,4),Q(113,8)] and max(vals)<=3*B
    # a >= 75/8: [30] gives 3x <= max(a, 9) = a; y > 5 - a/3 and y <= 23 - 2a force a < 54/5.
    assert 3*D-L==9<=Q(75,8) and 23-2*Q(54,5)==5-Q(54,5)/3
    for t in (12,15):    # a clock t in [12,15]
        assert 3*D<L+t and 3*D-L<=t and 5-Q(t,3)>=0 and 5-Q(t,3)>=13-t and Q(L,6)==10
    # 3a-15 < t < 27-3a/2 is empty for a >= 28/3, and 28/3 < 75/8.
    assert 3*Q(28,3)-15==27-Q(3,2)*Q(28,3) and Q(28,3)<Q(75,8)
    # y <= F(15) = F(12) <= max(10-a, 2) = 2 (23-a <= 15 and 10-a <= 2 for a >= 8).
    assert 23-Q(75,8)<=15 and 10-Q(75,8)<=2
    # A point with time t in [15,17]: centre (60-t)/4 in [43/4, 45/4], and
    # max(45/4-a, 12-43/4) <= 5-a/3 on [75/8, 54/5] (equality at a = 75/8).
    assert (L-15)/Q(4)==Q(45,4) and (L-17)/Q(4)==Q(43,4)
    for a in (Q(75,8),Q(54,5)):
        assert max(Q(45,4)-a,12-Q(43,4))<=5-a/3
    assert Q(45,4)-Q(75,8)==5-Q(75,8)/3
    # Centre L/3 = 20 on [17,23]: P <= F(17) + 3 <= 5.
    assert Q(L,3)==20 and max(20-17,23-20)==3 and 2+3==B
    print('Row 4, N = 2: 3P <= 23-a+(4a-37)_+ +(17-2a)_+ =',', '.join(map(str,vals)),
          'at a = 25/3, 17/2, 37/4, 75/8, all <= 15 = 3B; the clock and centre comparisons.')


def rows56_two():
    """B.4, Rows 5 and 6, N = 2."""
    out=[]
    for L,D,B,e,a0,lo0 in [(140,59,14,56,24,Q(59,3)),(84,37,9,36,Q(27,2),Q(37,3))]:
        h=L-D;Y=(D,-1)
        # 3a >= h: 3P <= 3D - L <= 3B.
        m=Model(L,Q(h,3),Q(D,2))
        m.comb([(1,m.z4(2,0,D,e)),(1,m.lip((0,1),Y))],3*m.F(D)-(3*D-L),'3a>=h')
        assert h-e<=Q(h,3) and 3*D-L<=3*B
        # a0 <= a <= h/3: 3P <= D - 3a/4 + (h-e-a)_+ (endpoints, and a = h-e if inside).
        cuts=sorted({Q(a0),Q(h,3)}|({Q(h-e)} if a0<h-e<Q(h,3) else set()))
        for lo,hi in zip(cuts,cuts[1:]):
            m=Model(L,lo,hi)
            m.comb([(1,m.z4(2,0,D,e)),(Q(1,4),m.z1([Y]*4))],
                   3*m.F(D)-(tlin((D,Q(-3,4)))+m.pos((h-e,-1))),'a0<=a<=h/3')
        v=[D-Q(3,4)*a+pos(h-e-a) for a in cuts]
        assert max(v)<=3*B
        out.append((cuts,v))
    # Rows 5, 6 with a < a0 (Row 6 on [37/3, 27/2], Row 5 on [59/3, 22]) and Row 5 with y > F(c)
    # on [22, 24] are the certificates lp-r6-n2-1, lp-r5-n2-1, lp-r5-n2-2 of check_certificates.py.
    # Row 5, 22 <= a <= 24, c = 27 + a/3.
    m=Model(140,22,24);Y=(59,-1);c=(27,Q(1,3));P=m.F(59);y=m.F(Y);Fc=m.F(c)
    assert tadd(59,tmul(3,c))==(140,1)
    hyp=y-Fc   # the case y <= F(c)
    m.comb([(6,hyp),(2,m.z1([59,c,c,c])),(2,m.z1([59,59,Y])),(2,m.z4(2,0,59,56))],
           12*P-168,'Row 5 12P')
    (c5,v5),(c6,v6)=out
    assert v5==[42,Q(161,4),Q(155,4)] and v6==[Q(215,8),Q(101,4)]
    print('Rows 5, 6, N = 2: 12P <= 4D-3a+4(h-e-a)_+ =',', '.join(str(4*x) for x in v5),
          'at a = 24, 25, 27 (Row 5, <= 168) and',', '.join(str(4*x) for x in v6),
          'at a = 27/2, 47/3 (Row 6, <= 108); 3P <= 3D-L = 37, 27;',
          'Row 5, 22 <= a <= 24, case y <= F(c): 12P <= 168.')


def row4_three_ranges():
    """B.5, Row 4, N = 3 on [23/4, 19/3] and [19/3, 20/3] (units L = 60, D = 23, B = 5);
    [20/3, 23/3] is row4_three_example()."""
    L,D,B,e=60,23,5,20;Y,Z=(23,-1),(23,-2)
    vals=[]
    for lo,hi,n in [(Q(23,4),Q(37,6),5),(Q(37,6),Q(19,3),6)]:
        m=Model(L,lo,hi)
        m.comb([(1,m.z4(5,2,D,e)),(Q(2,n),m.z1([Z]*n))],
               4*m.F(D)-(tlin(Y)+m.pos((-37,6))+Q(2,n)*var('a')),'Row 4 N=3 (5,2)')
        vals+=[23-a+pos(6*a-37)+2*a/n for a in (lo,hi)]
    assert vals==[Q(391,20),Q(193,10),Q(170,9),Q(178,9)] and max(vals)<=4*B
    v2=[]
    for lo,hi in [(Q(19,3),Q(32,5)),(Q(32,5),Q(20,3))]:   # kink of max(a,32-4a) at 32/5
        m=Model(L,lo,hi)
        rhs=var('a') if m.sign((-32,5))>0 else tlin((32,-4))
        m.comb([(2,m.z1([D,D,Z,Z])),(1,m.z1([Y]*4))],4*m.F(D)-3*rhs,'Row 4 N=3 [202],[040]')
    v2=[Q(3,4)*max(a,32-4*a) for a in (Q(19,3),Q(32,5),Q(20,3))]
    assert v2==[5,Q(24,5),5] and max(v2)<=B
    print('Row 4, N = 3: 4P <= 23-a+(6a-37)_+ +2a/n (n = 5, 6) =',', '.join(map(str,vals)),
          'at a = 23/4, 37/6 | 37/6, 19/3, all <= 20; P <= (3/4)max(a,32-4a) =',
          ', '.join(map(str,v2)),'at a = 19/3, 32/5, 20/3, all <= 5.')


def row5_outer():
    """B.5, Row 5, outer ranges (units L = 420, D = 177, B = 42), 177/4 < a <= 59:
    19P/3 <= 111+3a+T <= 265 (a <= 49), 10P <= 420 (49 <= a <= 51), and the
    weights 5, 4, 6 giving 47P <= 1974 (a >= 107/2)."""
    L,D,B=420,177,42;Y,Z=(177,-1),(177,-2);a=var('a')
    assert L-2*D==66 and 7*66<=L+Q(177,4) and Q(177,4)<49<51<Q(107,2)<59==Q(D,3)
    def letters(m):
        P=m.F(D);return P,m.W(D),m.W(Y),m.F(Z),m.F(66)
    def z8(m):   # (Z8) from the two (Z1) inequalities and reflection
        P,p,q,r,T=letters(m)
        rows=[(1,m.z1([(66,1),D,D])),(1,m.z1([(66,2),D,Y]))]
        m.comb(rows,m.F((354,-2))-(144-P-2*p+r+T),'Z8');return rows
    def z9(m,which):   # (Z9) with max(P,3q) replaced by P or by 3q
        P,p,q,r,T=letters(m)
        mg=[m.merge(Z,(0,3)),m.merge((0,2),D)] if which=='P' else [m.merge(Y,(0,3)),m.merge((0,2),Y)]
        rows=[(1,x) for x in mg]+[(1,m.z1([Y,(243,-2),(0,4)]))]
        mx=P if which=='P' else 3*q
        m.comb(rows,P+mx+m.F((0,4))-3*a+33-m.F((243,-3)),'Z9 '+which);return rows
    T7=lambda m:(Q(1,7),m.z1([66]*7))               # 7T <= a
    # a <= 49.
    m=Model(L,Q(177,4),49);P,p,q,r,T=letters(m)
    rows=[(1,m.merge(Z,Z)),(1,m.merge(Z,Y)),(Q(1,3),m.merge(D,Z)),(Q(2,3),m.merge(Y,Y)),
          (1,m.mono((243,-3),(354,-5)))]+z8(m)+z9(m,'P')+[(1,m.mono(D,(0,4)))]
    m.comb(rows,Q(19,3)*P-111-3*a-T,'Row 5 19P/3')
    m.comb(rows+[T7(m)],Q(19,3)*P-111-3*a-a/7,'Row 5 19P/3')
    v1=[111+3*x+x/7 for x in (Q(177,4),Q(49))]
    assert v1[1]==265<Q(19*B,3) and v1[0]<v1[1]
    # 49 <= a <= 51: 10P <= 8a-21+T+3r, then 5r <= a on [49,50], 6r <= a on [50,51].
    v2=[]
    for lo,hi,n in [(49,50,5),(50,51,6)]:
        m=Model(L,lo,hi);P,p,q,r,T=letters(m)
        first=[(1,m.merge(Y,(243,-3))),(1,m.lip((420,-5),D))]+z9(m,'P')
        m.comb(first,3*P+q-4*a+66,'3P+q')
        rows=[(2*w,x) for w,x in first]+[(1,m.mono(243,(354,-2)))]+z8(m)
        m.comb(rows,10*P-8*a+21-T-3*r,'Row 5 10P')
        m.comb(rows+[T7(m),(Q(3,n),m.z1([Z]*n))],10*P-8*a+21-a/7-Q(3,n)*a,'Row 5 10P')
        v2+=[8*x-21+x/7+Q(3,n)*x for x in (Q(lo),Q(hi))]
    assert max(v2)<=10*B and 10*B-v2[-1]==Q(3,14)
    # a >= 107/2: the three lines and weights 5, 4, 6.
    v3=[]
    for lo,hi in [(Q(107,2),Q(111,2)),(Q(111,2),59)]:
        m=Model(L,lo,hi);P,p,q,r,T=letters(m)
        an=[(1,m.anchor(1,1,Z,(243,-3))),(1,m.anchor(1,4,Z,243))]
        l1=an+z9(m,'P');l2=an+z9(m,'q')
        m.comb(l1,3*P+2*r-354+4*a,'line 1');m.comb(l2,5*P-3*p-r-354+4*a,'line 2')
        fb=m.mono(243,(354,-2)) if hi<=Q(111,2) else m.lip((354,-2),243)
        mx=aslin(111) if hi<=Q(111,2) else 2*a
        l3=[(1,fb)]+z8(m)
        m.comb(l3,2*P+2*p-r-mx-T,'line 3')
        rows=[(5*w,x) for w,x in l1]+[(4*w,x) for w,x in l2]+[(6*w,x) for w,x in l3]
        m.comb(rows+[(Q(6,7),T7(m)[1])],47*P-9*(354-4*a)-6*mx-6*a/7,'Row 5 47P')
        v3+=[9*(354-4*x)+6*max(111,2*x)+6*x/7 for x in (Q(lo),Q(hi))]
    assert max(v3)<=47*B and 47*B-v3[0]==Q(15,7)
    print('Row 5, outer ranges (L = 420): 19P/3 <= 111+3a+a/7 = 265 < 266 at a = 49;',
          '10P <= 8a-21+a/7+3a/5 | +a/2 =',', '.join(map(str,v2)),'at a = 49, 50 | 50, 51 (<= 420);',
          'weights 5, 4, 6: 47P <= 9(354-4a)+6max(111,2a)+6a/7 =',', '.join(map(str,v3)),
          'at a = 107/2, 111/2 | 111/2, 59 (<= 1974).')


def row5_middle():
    """B.5, Row 5, middle range, 35 <= a <= 107/3 (units L = 280, D = 118, B = 28):
    the six inequalities (a)-(f) re-derived from the merges, anchors, (win-scale),
    (Z1) and Lipschitz steps named in the text, and their sum with weights
    (1,5,1,1,9,1), 45P <= 1260 = 45B. (a <= 35 is row5_lipschitz().)"""
    m=Model(280,35,Q(107,3));F,W=m.F,m.W;a=var('a')
    Y,Z=(118,-1),(118,-2)
    P,q,r=F(118),W(Y),F(Z)
    T,t,u,v=F(44),F(40),F((0,2)),F((0,3))
    J,M,R,K,X1,F120=F((280,-5)),F((44,2)),F(122),F((280,-4)),F((-44,4)),F(120)
    assert F((162,-4))==aslin(0) and F((324,-2))==184-2*a   # H_4 = 0, F(2a-44) = 0
    hh=lambda i:(162,-i)
    lines=[
      ([(5,m.merge(hh(1),hh(1))),(4,m.merge(hh(0),hh(3))),(1,m.merge(hh(1),hh(2))),
        (3,m.merge(hh(2),hh(2))),(5,m.merge(hh(2),hh(3))),
        (5,m.lip((324,-6),(44,2))),(2,m.mono((-44,5),(280,-4))),
        (7,m.merge(Y,(0,2))),(3,m.merge(Z,(0,3))),(3,m.merge(Y,(0,3))),
        (2,m.anchor(1,2,Z,hh(2))),(3,m.anchor(1,1,Z,hh(3)))],
       14*P+10*q+8*r+8*v+2*u+2*X1+5*M-4*K-3*J-41*a+788),
      ([(2,m.z1([118,118,(44,1)])),(1,m.scale(2,(44,1),Y)),(1,m.lip((192,-2),122))],
       4*P-2*(q+r)+R-78-2*T-M),
      ([(1,m.z1([118,118,(44,1)])),(1,m.lip((44,1),80)),(1,m.scale(2,80,Y)),
        (1,m.scale(2,40,Z)),(1,m.anchor(1,2,44,(236,-4)))],
       2*P+2*r+v-u+F120-2*t-112+2*a-M-K),
      ([(3,m.scale(3,40,44)),(2,m.scale(2,120,122)),(2,m.anchor(1,4,36,148)),
        (2,m.mono(96,(-44,4))),(1,m.mono(132,(280,-4)))],
       9*T-7*t+4*R-F120+2*J-3*K-80+2*a-2*X1),
      ([(1,m.anchor(1,3,40,118))],P+t+K-v-R-158+4*a),
      ([(1,m.anchor(1,4,44,(236,-2)))],T+J+M-K-u-44+a)]
    for i,(rows,target) in enumerate(lines): m.comb(rows,target,'Row 5 middle (%s)'%'abcdef'[i])
    tot=sum((w*tg for w,(rows,tg) in zip((1,5,1,1,9,1),lines)),aslin(0))
    assert tot==45*P-1260==45*P-45*28
    print('Row 5, 35 <= a <= 107/3 (L = 280): inequalities (a)-(f) re-derived; weights',
          '(1,5,1,1,9,1) give 45P <= 1260 = 45B.')


def row6_three():
    """B.5, Row 6, N = 3 (units L = 84, D = 37, B = 9): 14P <= 126 for 37/4 < a <= 10, and
    the case F(14) = F(16) of 10 <= a <= 11 (16P/3 <= 48, 66P <= 594)."""
    L,D,B=84,37,9;Y,Z,Y2,Z2=(37,-1),(37,-2),(74,-2),(74,-4);a=var('a')
    def letters(m):
        return m.F(D),m.W(D),m.W(Y),m.F(Z),m.F(Z2),m.F(Y2),m.F(10)
    def z8(m):
        P,p,q,r,J,K,T=letters(m)
        rows=[(1,m.z1([(10,1),D,D])),(1,m.z1([(10,2),D,Y]))]
        m.comb(rows,K-(32-3*p-q+T),'Z8/Z11');return rows
    # a <= 10.
    m=Model(L,Q(37,4),10);P,p,q,r,J,K,T=letters(m);U=(74,-5)
    m.comb([(1,m.merge(Y,Y,2))]+z8(m),3*P+J-32-r-T,'Z11 second')
    rows=([(1,m.scale(2,U,Y)),(1,m.mono(47,(148,-10))),(2,m.merge(Z,Z)),(3,m.merge(Y,Y,2))]
          +[(4*w,x) for w,x in z8(m)])
    m.comb(rows,13*P+J-123-4*T,'Row 6 13P')
    m.comb(rows+[(4,m.lip((0,1),10)),(1,m.lip(Z2,D))],14*P-14*B,'Row 6 14P')
    # a >= 11 and the case 10 <= a <= 11, F(14) < F(16): the certificates lp-r6-n3-3,
    # lp-r6-n3-2 of check_certificates.py.
    # 10 <= a <= 11, F(14) = F(16) = C; hyp is F(16) - F(14) <= 0.
    for lo,hi in [(Q(21,2),11),(10,Q(21,2))]:
        m=Model(L,lo,hi);P,p,q,r,J,K,T=letters(m)
        C=m.F(14);hyp=m.F(16)-C;U=m.F((74,-5));S=m.F((36,-1));Tp=m.F(36)
        E=m.F((36,-2));Ups=m.F((11,1));A=m.F((0,2))
        z12=[(1,m.slice((36,37),((0,1),(36,-2)))),(1,m.mono(37,(48,-1))),(1,m.z1([Y,36,(11,2)]))]
        m.comb(z12,2*P-S+E+q-37+2*a-Ups,'Z12')
        if lo==Q(21,2):
            mg=[(1,m.merge((36,-1),(74,-2))),(1,m.merge((36,-1),(74,-3))),(1,m.merge((36,-1),(74,-4))),
                (1,m.merge(Z,Z)),(1,m.merge(Y,Z)),(1,m.merge(Y,Y)),(1,m.mono(D,(-26,6)))]
            m.comb(mg,3*(S-E)+3*(q+r)-3*a+P,'3(S-E)+3(q+r)')
            rows=[(Q(w,3),x) for w,x in mg]+z12
            m.comb(rows,Q(7,3)*P+2*q+r-37+a-Ups,'7P/3')
            rows+=z8(m)+[(1,m.mono(31,(10,2))),(1,m.scale(2,(0,1),Q(31,2))),(2,m.mono(14,Q(31,2))),
                         (1,m.lip((0,2),(11,1))),(2,m.mono(Z,16)),(2,hyp)]
            m.comb(rows,Q(16,3)*P-48,'16P/3')
        else:
            z11=[(7,m.merge(Z,Y)),(4,m.merge(Y,Y)),(3,m.merge(D,Z))]+[(7*w,x) for w,x in z8(m)]
            t11=7*(J-2*r)-224+24*P-2*q
            m.comb(z11,t11,'7(J-2r)')
            EC=[(1,m.mono((36,-2),16)),(1,hyp)]          # E <= C
            la=[(1,m.slice((36,37),((0,1),15))),(1,m.mono(14,15)),(1,m.mono(37,(48,-1))),
                (Q(1,2),m.scale(2,16,Z)),(1,hyp),(Q(1,2),m.mono(32,Z2))]
            lb=[(1,m.merge((36,-1),(74,-4))),(1,m.merge(36,(74,-4))),(1,m.merge(36,(74,-3))),
                (1,m.merge(Y,Z)),(1,m.lip((-26,6),D))]+EC
            lc=[(1,m.scale(2,(74,-5),(36,-1))),(1,m.mono((16,2),(-64,10))),(1,m.lip((16,2),D)),
                (1,m.z1([36,(36,-1),(12,2)])),(1,m.lip((11,1),(12,1))),(1,m.mono((11,1),(74,-5)))]+EC
            ta=2*P+r-Tp-16+a-J
            tb=P+2*Tp-S-C+2*J+q+r-63+3*a-2*U
            tc=2*S+Tp-C+P-7*a+54-3*U
            for rr,tt,nm in [(la,ta,'(a)'),(lb,tb,'(b)'),(lc,tc,'(c)')]: m.comb(rr,tt,'Row 6 '+nm)
            # (Z12) with E = C, Upsilon = U, three times; T' <= P; then U <= J - 2r.
            z12c=z12+[(1,m.mono(14,(36,-2))),(1,m.mono((11,1),(74,-5)))]
            t12=2*P-S+C+q-37+2*a-U
            m.comb(z12c,t12,'Z12 with E=C, Upsilon=U')
            s18=5*ta+tb+2*tc+3*t12+(Tp-P)
            assert s18==18*P+4*q+6*r-146-3*J-11*U
            m.comb([(1,m.mono(36,37)),(11,m.merge(Z,Z))],(Tp-P)+11*(U+2*r-J),'T<=P, U<=J-2r')
            assert s18+11*(U+2*r-J)+2*t11==66*P-594==66*P-66*B
    print('Row 6, N = 3: 14P <= 126 (a <= 10); 10 <= a <= 11, F(14) = F(16):',
          '16P/3 <= 48, 66P <= 594.')


def row6_four():
    """B.6, Row 6, N = 4 (units L = 84, D = 37, B = 9), 37/5 < a <= 37/4: the
    bounds on [37/5,47/6] and [47/6,42/5] (3P <= 42-2a+(7a-57)_+, equal to 27 = 3B
    at a = 42/5), the case 42/5 <= a <= 17/2 (6P <= 54) and the case
    17/2 <= a <= 37/4 (47P <= 624-24a+8(3a-27)_+ +a/3, 422 5/6 < 423 at a = 17/2)."""
    L,D,B=84,37,9;a=var('a')
    X1,Y1,u_,v_,q_=(37,-2),(47,-3),(37,-3),(47,-4),(-10,4)
    def ws(m): return [m.W((37,-i)) for i in range(4)]
    m=Model(L,Q(37,5),Q(47,6))
    m.comb([(1,m.z4(5,2,D,36)),(Q(1,2),m.z1([X1]*4)),(Q(1,3),m.z1([u_]*6))],
           4*m.F(D)-37+a/6,'Row 6 N=4 first')
    v0=[37-x/6 for x in (Q(37,5),Q(47,6))];assert max(v0)<4*B
    for lo,hi in [(Q(47,6),Q(57,7)),(Q(57,7),Q(42,5))]:
        m=Model(L,lo,hi)
        mg=[m.merge((47,-4),(47,-2)),m.merge((47,-3),(47,-2)),m.merge((47,-4),47),
            m.merge((47,-3),47),m.merge((47,-1),(47,-1))]
        lp=m.mono(D,(94,-7)) if hi<=Q(57,7) else m.lip((94,-7),D)
        m.comb([(1,x) for x in mg]+[(1,lp)],3*m.F(D)-42+2*a-m.pos((-57,7)),'Row 6 3P')
    v1=[42-2*x+pos(7*x-57) for x in (Q(47,6),Q(57,7),Q(42,5))]
    assert v1==[Q(79,3),Q(180,7),27] and max(v1)<=3*B
    # (Z13), on [42/5, 9] by (win-scale) on [10+a, X1], on [9, 37/4] by Lipschitz.
    def z13(m):
        if m.hi<=9: return [(1,m.scale(2,(10,1),X1)),(2,m.z1([D,D,(10,1)]))]
        return [(2,m.mono(X1,(10,1))),(1,m.lip((74,-4),(20,2))),(2,m.z1([D,D,(10,1)]))]
    def z13t(m):
        w=ws(m);M=m.F(10)
        return (m.F((20,2))+2*m.F(X1)-2*M-2*a+4*w[0]-2*m.pos((-27,3))-m.F((74,-4)))
    # Case 42/5 <= a <= 17/2.
    m=Model(L,Q(42,5),Q(17,2));w=ws(m);P=m.F(D)
    assert m.F(X1)==w[2]+w[3] and P==sum(w,aslin(0))
    m.le(tmul(2,u_),q_)                                  # q = 4a-10 >= 2u (equality at 42/5)
    m.comb(z13(m),z13t(m),'Z13')
    rows=[(1,m.z1([v_,tadd(q_,(0,1)),47])),(1,m.z1([v_,(47,-1),tadd(q_,(0,2))])),
          (1,m.merge(Y1,X1)),(1,m.merge(Y1,(37,-1))),(1,m.merge((47,-2),(37,-1))),
          (1,m.anchor(1,2,10,(74,-6))),(1,m.wmono((74,-4),tadd(q_,(0,2)),2)),
          (1,m.anchor(1,1,10,u_)),(1,m.lip((20,2),D))]+z13(m)
    m.comb(rows,6*P-54+a-2*w[1]-w[2]-w[3],'Row 6 6P')
    m.comb(rows+[(1,m.z1([(37,-1),(37,-1),X1,u_]))],6*P-6*B,'Row 6 6P [0211]')
    # Case 17/2 <= a <= 37/4 (kink of (3a-27)_+ at 9).
    v2=[]
    for lo,hi in [(Q(17,2),9),(9,Q(37,4))]:
        m=Model(L,lo,hi);w=ws(m);P=m.F(D);M=m.F(10);H=m.F((0,2));FX=m.F(X1)
        assert FX==P-w[0]-w[1]
        i1=[(1,m.anchor(1,2,10,X1)),(1,m.anchor(2,2,X1,Y1)),(1,m.anchor(1,4,10,(74,-4))),
            (1,m.z1([(37,-1),(47,-2),(0,4)]))]
        m.comb(i1,2*M+2*FX+w[1]+m.F((74,-4))-3*H-84+8*a,'I1')
        cb=[(3,m.slice((X1,20),((0,2),(0,2)))),(3,m.scale(2,(0,1),10)),(1,m.mono(D,(20,2)))]
        m.comb(cb,3*(2*M+H-FX)-4*m.F((20,2))+4*P,'F(20+2a)-P')
        m.comb(z13(m),z13t(m),'Z13')
        rows=[(4*x,y) for x,y in i1]+cb+[(4*x,y) for x,y in z13(m)]
        t17=17*P-9*w[1]+3*w[0]+6*M-9*H-336+24*a-8*m.pos((-27,3))
        m.comb(rows,t17,'Row 6 17P')
        pr1=[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3)];pr2=[(0,0),(0,1),(1,1),(1,2),(1,3),(2,3)]
        pairs=([(2,m.merge((37,-i),(37,-k))) for i,k in pr1]+[(1,m.merge((37,-i),(37,-k))) for i,k in pr2]
               +[(3,m.scale(2,(0,1),u_))])   # F(74-6a) >= 2w3 + H; F(74) = 32 + M
        t10=10*P+3*w[1]-w[0]+3*H-3*M-96
        m.comb(pairs,t10,'Row 6 10P')
        assert 3*t10+t17==47*P-3*M-624+24*a-8*m.pos((-27,3))
        m.comb(rows+[(3*x,y) for x,y in pairs]+[(Q(1,3),m.z1([10]*9))],
               47*P-624+24*a-8*m.pos((-27,3))-a/3,'Row 6 47P')
        v2+=[624-24*x+8*pos(3*x-27)+x/3 for x in (Q(lo),Q(hi))]
    assert v2[0]==Q(2537,6) and 47*B-v2[0]==Q(1,6) and max(v2)<47*B
    print('Row 6, N = 4: 4P <= 37-a/6 < 36 on [37/5,47/6]; 3P <= 42-2a+(7a-57)_+ =',
          ', '.join(map(str,v1)),'at a = 47/6, 57/7, 42/5 (<= 27, margin 0 at 42/5);',
          '6P <= 54 on [42/5,17/2]; 47P <= 624-24a+8(3a-27)_+ +a/3 =',
          ', '.join(map(str,v2)),'at a = 17/2, 9 | 9, 37/4 (< 423, margin 1/6 at 17/2).')


if __name__ == "__main__":
    low()
    large()
    starts()
    column_sums()
    combinations()
    row5_lipschitz()
    row4_three_example()
    low_corners()
    reduction_row4()
    rows123_extra()
    row4_two()
    rows56_two()
    row4_three_ranges()
    row5_outer()
    row5_middle()
    row6_three()
    row6_four()
    print("Common endpoints and weighted sums passed.")
