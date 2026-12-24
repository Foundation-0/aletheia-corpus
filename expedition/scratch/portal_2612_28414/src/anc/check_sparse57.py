"""Section 13. Six sparse inequalities, including the quadratic tail."""
from fractions import Fraction as Q
if not __debug__: raise RuntimeError("Enable assertions (do not run with -O).")


def excess(p, r, x, h, w):
    m = p - 1

    def layer(k):
        return h + (k - r + max(0, k - r)) / 2

    return (
        x + layer(2) - 2*w,
        (p-2)*x + 2*layer(2) - p*w,
        (p-3)*x + layer(3) - p*w,
        2*x + layer(4) - 7*w,
        (2-Q(1,m))*x + layer(p)/m - p*w,
        2*x + 2*layer(m)/m - p*w,
    )


def at_integer(p, n, right):
    w = Q(2, n+3)
    x = Q(1,2) if right else w
    h = Q(1,2) if right else Q((n+2)**2, 4*(n+3))
    return tuple((n+3)*v for v in excess(p, Q(n), x, h, w))


for p in (5,7):
    for r in (Q(3), Q(260,79), Q(4)):
        w = max(2-r/2, Q(28,79))
        for x in (w, Q(1,2)):
            assert max(excess(p, r, x, 2-3*x, w)) <= 0
    for right in (False, True):
        for n in range(4,9):
            assert max(at_integer(p, n, right)) <= 0
        # For n >= 8 all terms (k-n)_+ are zero. The factor n+3
        # clears the only variable denominator. The result has degree
        # at most two, so its second difference is constant.
        for a,b,c in zip(*(at_integer(p,n,right) for n in (8,9,10))):
            assert a <= 0 and b-a <= 0 and c-2*b+a <= 0
    print('p =',p,'sparse endpoints and quadratic tails passed')

# Lemma fs-checks (iv): the extreme index I = m.
for p,expected in ((5,[(Q(19,10),Q(5,2)),(Q(1363,790),Q(140,79)),(Q(13,10),Q(140,79))]),
                   (7,[(Q(27,10),Q(7,2)),(Q(1949,790),Q(196,79)),(Q(19,10),Q(196,79))])):
    got=[((p+1)*(7-r)/10-Q(1,2), p*max(2-r/2,Q(28,79))) for r in (Q(3),Q(260,79),Q(4))]
    assert got==expected and all(a<=b for a,b in got)
# n = 4: W >= 2/7 < x < 1/3, Theta <= 2+(p-7)x; p = 5: 2-2x < 10/7 <= 5W; p = 7: 2 <= 7W.
assert 2-2*Q(2,7)==Q(10,7)==5*Q(2,7) and 7*Q(2,7)==2
assert 3-6*Q(1,3)==1 and Q(2,7)>Q(1,4)
print('extreme index I = m (n = 3, 4): passed')
