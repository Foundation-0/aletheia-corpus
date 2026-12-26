"""Sections 11 and 12. Rational arithmetic for finite comparisons only."""
from fractions import Fraction as F
if not __debug__: raise RuntimeError("Enable assertions (do not run with -O).")

# Section 11, short target. Regression test of the polynomial identity at
# every kink in 3 <= r <= 100 and at the intersection of the two budgets.
count = 0
for n in range(3, 100):
    for p in range(3, 102, 2):   # the comparison does not use primality
        for r in (F(n), n + F(2,n+3), F(n+1)):
            w = 2*max(1-r/(n+1), r/((n+1)*(n+2)))
            q = r/p
            k = q//1 + 1
            excess = p*w - 2*(2*k-q)/(k*(k+1))
            assert excess >= 0
            if n < r < n+1:
                assert excess*p*k*(k+1)*(n+3)/2 == (
                    p*k*(p-3)+(p*k-n-1)*(p*k-n-2))
            count += 1
print('Short reflection (bounded regression):', count, 'comparisons')

# Kernels of order 2 and 3. For 3 <= r <= 4 the lower bound on W
# switches at 260/79. The conclusions are piecewise affine.
for r in (F(3), F(260,79), F(4)):
    w = max(2-r/2,F(28,79))
    assert max(F(3,2)-r/4,r/6) <= 2*w
    assert 8*w >= 6-r and 12*w >= 7-r
# Order 2, 4 <= r <= 6: 1 - r/9 <= 2W with the coarse bound W >= 2/(n+3),
# n = floor(r): on [4,5) n = 4, on [5,6) n = 5, at r = 6 n = 6. As 1 - r/9
# decreases, the left ends of the pieces suffice.
for lo, n in ((F(4), 4), (F(5), 5), (F(6), 6)):
    assert 1 - lo/9 <= 2*F(2, n+3)
assert 2*F(2,7) > F(5,9) and 2*F(2,8) > F(4,9) and 2*F(2,9) == F(4,9)
print('Orders 2 and 3: affine endpoint tests passed')

# Section 12. Last comparisons in the dense case r >= 6.
def quadratic_one(t):
    return F(5,4)+t*t/4
def quadratic_two(t):
    return 1+t-3*t*t/8
def line(t):
    return F(4,3)+2*t/9
def ratio(t):
    return 22*t/(10*t+3)
for t in (F(0),F(3,5)):
    assert line(t) >= max(quadratic_one(t),quadratic_two(t))
assert F(2,9) - 1 + F(3,4)*F(3,5) < 0
for t in (F(3,5),F(6,5)):
    assert ratio(t) >= quadratic_one(t)
    poly = 30*t**3-71*t*t+72*t-24
    assert poly == 8*(10*t+3)*(ratio(t)-quadratic_two(t))
    assert poly >= 0
assert 142**2-4*90*72 < 0
# First entry: with s = min(1, D+E) in [5t/6, 1], 1+t+t^2/4+s^2/4-t*s at the two
# ends of the s-range, and 1+t-59t^2/144 <= 1+t-3t^2/8.
for t in (F(1,10), F(3,5), F(1), F(6,5)):
    one = 1+t+t*t/4+F(1,4)-t
    assert one == quadratic_one(t)
    s5 = 5*t/6
    assert 1+t+t*t/4+s5*s5/4-t*s5 == 1+t-F(59,144)*t*t <= quadratic_two(t)
# Second entry: the polynomial identity
# (1-E/3+3D/10)(1-E/6) - (1-E+(D^2+E^2)/2) = E(1/2-4E/9)+3D/10-DE/20-D^2/2,
# both sides of degree <= 2 in each of D, E, checked on a 3 x 3 grid (which
# determines such a polynomial), and the bound E/18 at the grid points of
# 0 <= D <= 1/2, D <= E <= 1 together with E/30 for E/3-3D/10-t(E-D)/4.
for D in (F(0), F(1,4), F(1,2)):
    for E in (F(0), F(1,2), F(1)):
        lhs = (1-E/3+3*D/10)*(1-E/6) - (1-E+(D*D+E*E)/2)
        rhs = E*(F(1,2)-4*E/9) + 3*D/10 - D*E/20 - D*D/2
        assert lhs == rhs
        if D <= E:
            assert rhs >= E/18 >= 0
            assert E/3-3*D/10-F(6,5)*(E-D)/4 >= E/30
assert F(1,2)-F(4,9) == F(1,18)
print('Dense long targets: endpoint and derivative tests passed')

# Section 12. Sparse long targets, last case j = 2 with p >= (n-2)I+I'+2:
# Delta(I,I') = (3n-11)I-(n-1)(I'+2) and the parity / coarse bounds, which are
# affine in n; checked at n = 7..300 and through their slopes.
def Delta(n, I, J):
    return (3*n-11)*I-(n-1)*(J+2)
for n in range(7, 301):
    for I in range(3, 40):
        for J in range(0, I+1):
            assert Delta(n, I, J) >= (2*n-10)*I-2*n+2 >= 4*n-28 >= 0
    assert Delta(n, 2, 1) == 3*n-19 >= 2 and Delta(n, 2, 0) == 4*n-20 >= Delta(n, 2, 1)
    assert 4*(2*n+1)-6*(n+3) == 2*n-14 >= 0
    v = 4*max(n, 11)-3*(n+3)
    assert v == (35-3*n if n <= 11 else n-9) and v > 0
    # the needed inequality 4p >= (I+I'+2)(n+3) at the extremal p of each support
    for I, J, p in ((2, 1, 2*n-1), (2, 0, 2*n-2), (2, 2, 2*n+1), (1, 0, max(n, 11))):
        assert 4*p-(I+J+2)*(n+3) >= 0
# slopes in n of the affine expressions (all nonnegative), so the values at n = 7 decide
assert (Delta(8,2,1)-Delta(7,2,1), 2*8-14-(2*7-14), (8-9)-(7-9)) == (3, 2, 1)
print('Sparse long targets: parity and affine bounds for n >= 7 passed')
