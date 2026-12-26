"""CPU exact witnesses for Round 2. No local imports or input files.

A check is one successful require() call. Groups are named in the report.
Real scalars are integers or Fraction. G implements Q[i] with exact pairs.
"""
from fractions import Fraction as F
from itertools import product, combinations, combinations_with_replacement
from math import factorial
from collections import Counter
import json


counts = Counter()
data = {}


def require(key, cond):
    if not cond:
        raise RuntimeError(f"Failed {key} at predicate {counts[key]+1}")
    counts[key] += 1


def note(key, **fields):
    data[key] = fields


class G:
    __slots__ = ("x", "y")

    def __init__(self, x, y=0):
        self.x, self.y = F(x), F(y)

    def __eq__(self, z):
        return (self.x, self.y) == parts(z)

    def __neg__(self):
        return G(-self.x, -self.y)

    def __add__(self, z):
        a, b = parts(z)
        return G(self.x+a, self.y+b)

    __radd__ = __add__

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return -self + z

    def __mul__(self, z):
        a, b = parts(z)
        return G(self.x*a-self.y*b, self.x*b+self.y*a)

    __rmul__ = __mul__

    def __pow__(self, n):
        v = 1
        for _ in range(n):
            v = self*v
        return v

    def __str__(self):
        return f"({self.x},{self.y})"


def parts(z):
    return (z.x, z.y) if isinstance(z, G) else (z, 0)


def bar(z):
    return G(z.x, -z.y) if isinstance(z, G) else z


def sq(z):
    x, y = parts(z)
    return x*x+y*y


def inv(z):
    return bar(z)*F(1, sq(z))


def matrix(n, m, f):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def diag(s):
    return matrix(len(s), len(s), lambda i, j: s[i] if i == j else 0)


def eye(n):
    return diag([1]*n)


def adj(a):
    return [[bar(v) for v in col] for col in zip(*a, strict=True)]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def plus(*args):
    return [[sum(col) for col in zip(*rows, strict=True)] for rows in zip(*args, strict=True)]


def sub(a, b):
    return plus(a, scale(-1, b))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mv(a, v):
    return [dot(row, v) for row in a]


def mm(a, *rest):
    for b in rest:
        cols = list(zip(*b, strict=True))
        a = [[dot(row, col) for col in cols] for row in a]
    return a


def outer(x):
    return [[u*bar(v) for v in x] for u in x]


def det(a):
    if not a:
        return 1
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]))


def norm2(x):
    return sum(map(sq, x))


def dist2(x, y):
    return sum(sq(a-b) for a, b in zip(x, y, strict=True))


def axis(u, b):
    return sub(eye(len(u)), scale(b, outer(u)))


def path(hs, n):
    p = eye(n)
    for h in hs:
        p = mm(h, p)
    return p


def real(a):
    x = [[parts(z)[0] for z in row] for row in a]
    y = [[parts(z)[1] for z in row] for row in a]
    return [r+s for r, s in zip(x+y, scale(-1, y)+x, strict=True)]


def norm_inf(a):
    return max(sum(abs(x) for x in row) for row in a)


def wy(us, bs):
    # C=(I+strict_lower(Gram) B)^(-1) via a finite nilpotent series
    n = len(bs)
    u = [list(row) for row in zip(*us, strict=True)]
    gram = mm(adj(u), u)
    l = matrix(n, n, lambda i, j: gram[i][j] if i > j else 0)
    b = diag(bs)
    step = scale(-1, mm(l, b))
    c = eye(n)
    for _ in range(n-1):
        c = plus(eye(n), mm(step, c))
    return u, gram, l, c, mm(b, c)


def check_wy():
    one, two = [1, 0], [0, 1]
    mix = [F(3, 5), G(0, F(4, 5))]
    us = [one, mix, two, [F(5, 13), F(12, 13)]]
    bs = [F(1, 2), G(1, F(-3, 4)), 2, 1-G(F(3, 5), F(4, 5))]
    for keys, gates in [(us, bs), (us+[[0, 0], mix], bs+[1, 0]),
                        ([[0, 0]], [1]), ([[F(1, 2), 0], two], [1, 1])]:
        u, g, l, c, t = wy(keys, gates)
        b = diag(gates)
        hs = [axis(k, v) for k, v in zip(keys, gates, strict=True)]
        p = path(hs, 2)
        n = len(gates)
        require("W1", p == sub(eye(2), mm(u, t, adj(u))))
        require("W1", t == sub(b, mm(b, l, t)))
        require("W1", mm(plus(eye(n), mm(l, b)), c) == eye(n))
        if all(v != 0 for v in gates):
            require("W1", mm(t, plus(diag(list(map(inv, gates))), l)) == eye(n))
        for i in range(n):
            for j in range(i):
                z = mv(path(hs[j+1:i], 2), keys[j])
                require("W1", t[i][j] == -gates[i]*gates[j]*dot(list(map(bar, keys[i])), z))
        w = [2*parts(v)[0]-sq(v)*norm2(k) for v, k in zip(gates, keys, strict=True)]
        defect = sub(plus(t, adj(t)), mm(adj(t), g, t))
        require("W2", defect == mm(adj(c), diag(w), c))
        loss = sub(eye(2), mm(adj(p), p))
        require("W2", loss == mm(u, defect, adj(u)))
        acc = scale(0, eye(2))
        for i, k in enumerate(keys):
            before = path(hs[:i], 2)
            acc = plus(acc, scale(w[i], mm(adj(before), outer(k), before)))
        require("W2", acc == loss)
        if n == 1:
            require("W2", p == eye(2) and defect == [[2]] and loss == scale(0, eye(2)))
        if n != 4:
            continue
        rev = [row[::-1] for row in t[::-1]]
        v = [row[::-1] for row in u]
        require("W1", p == sub(eye(2), mm(v, rev, adj(v))))
        require("W1", p != path(hs[::-1], 2) and rev != adj(t))
        a, *_, ta = wy(keys[:2], gates[:2])
        d, *_, td = wy(keys[2:], gates[2:])
        require("W1", [row[:2] for row in t[2:]] == scale(-1, mm(td, adj(d), a, ta)))
        require("W2", sq(det(p)) == F(9, 64))
    require("W2", axis([0, 0], 1) == axis([0, 0], 0) == eye(2))
    # A real SPD pair with different orders.
    a, b = axis(one, F(1, 2)), axis([F(3, 5), F(4, 5)], F(1, 2))
    require("W1", mm(a, b) != mm(b, a) and mm(a, b, b, a) != mm(b, a, a, b))
    r = F(1, 2)
    for n in [1, 2, 4, 8, 16, 32, 64]:
        p = path([axis(one, 1-r)]*n, 2)
        require("W3", p == diag([r**n, 1]) and det(p) != 0)
        require("W3", norm_inf(p)*norm_inf(diag([inv(r**n), 1])) == 2**n)
        require("W3", path([axis(one, 1-r), axis(two, 1-r)]*n, 2) == scale(r**n, eye(2)))
        for beta in [1-r, 2]:
            t = matrix(n, n, lambda i, j: beta if i == j else
                       (-beta**2*(1-beta)**(i-j-1) if i > j else 0))
            ti = matrix(n, n, lambda i, j: inv(beta) if i == j else int(i > j))
            require("W3", mm(t, ti) == eye(n))
            k = norm_inf(t)*norm_inf(ti)
            bound = (4*n-2)*(n-1+inv(beta))
            require("W3", k <= bound)
            require("W3", k == ((2*n-1)**2 if beta == 2 else beta*(2-r**(n-1))*(inv(beta)+n-1)))
            require("W3", 1-sum(map(sum, t)) == (1-beta)**n)
    require("W3", mm(axis(one, 1), axis(two, 1)) == scale(0, eye(2)))
    require("W3", norm_inf(diag([1, 2**32]))*norm_inf(diag([1, F(1, 2**32)])) == 2**32)
    # A unitary linear part permits unbounded affine state.
    x = 0
    for n in range(1, 25):
        x = -x+2*(-1)**n
        require("W4", x == 2*n*(-1)**n)
    note("W3", L=64, aligned_condition=2**64, reflection_T_inf=127**2,
         aligned_T_inf=F(65, 2)*(2-r**63))
    # A write destroys naive scale invariance. Homogenizing carries the denominator.
    f = [[r, r], [0, 1]]
    g = [[F(2, 3), 1], [0, 1]]
    h = [[-1, 2], [0, 1]]
    require("W4", mv(f, [2, 1]) == [F(3, 2), 1] and mv(f, [1, 1]) == [1, 1])
    require("W4", mm(mm(h, g), f) == mm(h, mm(g, f)))
    for c in [F(1, 5), -3, G(2, 1)]:
        x, y = mv(mm(h, g, f), [2*c, c])
        require("W4", x*inv(y) == mv(h, mv(g, mv(f, [2, 1])))[0])
    require("W4", mv(mm(h, g, f), [2, 1]) != mv(mm(h, g, f), [1, 1]))
    require("W4", mv(mm(h, g, f), [2, 1]) != mv(mm(h, g), [2, 1]))
    # Constant-sized bound on T when the radius is bounded strictly below 1.
    for z in [G(0, r), G(-r), G(F(3, 10), F(2, 5))]:
        require("W2", (1-sq(z))*inv(sq(1-z)) >= F(1, 3))


def hop(a, b):
    d = sq(a)+sq(b)
    if d == 0:
        raise RuntimeError("undefined ray")
    x, y = parts(bar(a)*b)
    return [2*x*inv(d), 2*y*inv(d), (sq(a)-sq(b))*inv(d)]


def D(r, z):
    return (1+r*r+(1-r*r)*z)*F(1, 2)


def proj_checks():
    north, south = hop(1, 0), hop(0, 1)
    phase = G(F(3, 5), F(4, 5))
    rays = [(1, x) for x in [0, 1, -1, 2, -2, G(1, 1), G(-1, -1), G(3, -2)]]+[(0, 1)]
    for r, unit in product([F(1, 2), F(1, 3), F(3, 4), F(1)], [1, phase, G(0, 1)]):
        a = r*unit
        h = diag([1, a])
        for x in rays:
            s, s1 = hop(*x), hop(*mv(h, x))
            z = s[2]
            d = D(r, z)
            require("P1", norm2(s1) == 1 and s1 == hop(*mv(h, [G(1, 2)*v for v in x])))
            require("P1", norm2(mv(h, x)) == norm2(x)*d)
            require("P1", dist2(s1, north)*d == r*r*dist2(s, north))
            require("P1", (r*r < d) == (r < 1 and z > -1))
            require("P1", s1[2] == hop(x[0], r*x[1])[2])
            for k in [1, 2, 8, 32]:
                p = path([h]*k, 2)
                factor2 = sq(det(p))*norm2(x)**2*inv(norm2(mv(p, x))**2)
                require("P2", factor2 == (r**k*inv(D(r**k, z)))**2)
                if abs(z) == 1:
                    require("P2", factor2 == r**(2*k*z.numerator))
            for y in rays:
                t = hop(*y)
                require("P1", dist2(s1, hop(*mv(h, y)))*d*D(r, t[2]) == r*r*dist2(s, t))
        require("P2", hop(*mv(h, [0, 1])) == south)
        require("P2", mm(diag([a, 1]), h) == scale(a, eye(2)))
    r = F(1, 2)
    for w, target in [(2, F(25, 16)), (G(1, 1), 1), (1, F(16, 25))]:
        x = dist2(hop(1, w), hop(1, -w))
        require("P1", dist2(hop(1, r*w), hop(1, -r*w)) == target*x)
    require("P1", D(r, F(-1, 3)) == r and D(r, -1) == r*r)
    require("P1", mv(diag([1, 0]), [0, 1]) == [0, 0] and hop(2, 0) == north)
    # Projective chart and Cayley parametrization, except a=-1.
    for a in [G(0, r), r, G(0, 1), G(0), G(-1, F(1, 2))]:
        y = (1-a)*inv(1+a)
        require("P3", (1-y)*inv(1+y) == a and parts(y)[0]*sq(1+a) == 1-sq(a))
    # Switching field breaks the one-step phase independence.
    h = axis([F(3, 5), F(4, 5)], r)
    p = mm(h, diag([1, G(0, r)]))
    require("P2", norm2(mv(h, [1, r])) != norm2(mv(h, [1, G(0, r)])))
    for x, y in combinations(rays, 2):
        lhs = dist2(hop(*mv(p, x)), hop(*mv(p, y)))*norm2(mv(p, x))*norm2(mv(p, y))
        require("P2", lhs == dist2(hop(*x), hop(*y))*sq(det(p))*norm2(x)*norm2(y))
    note("P1", south_rho=1, south_tangent=2, boundary_z=F(-1, 3),
         pair_ratio_sq=F(25, 16), hemisphere_Lip=F(4, 5))
    # A changing field can inject energy at an instant of zero torque.
    require("P3", -dot([0, 0, -1], north) == 1 and dot(north, south) == -1)
    # Axial ODE and transverse rotation in stereographic coordinates.
    for w in [G(1, 2), G(0, -1), G(F(3, 7), F(4, 7))]:
        a, g = F(2, 3), F(5, 7)
        x, y, z = hop(1, w)
        dw = G(-a, g)*w
        t = 1+sq(w)
        dt = 2*parts(bar(w)*dw)[0]
        require("P3", 2*(dw*t-w*dt)*inv(t*t) == G(-a*z, g)*G(x, y))
        require("P3", -2*dt*inv(t*t) == a*(1-z*z) == a*(x*x+y*y))
    require("P3", G(1, -2)**2+4 == G(1, -4))
    # e^2 bounded strictly above by geometric majorization after term 4.
    upper = sum(F(2**j, factorial(j)) for j in range(5))+F(2**5, factorial(5))*F(3, 2)
    require("P4", upper < 8)
    for x, g in product([F(1, 2), F(1), F(2), F(3)], [F(1, 10), F(1), F(4)]):
        a, b = x*g*F(1, 2), x*F(1, 2)
        qc = ((1-x)**2+a*a)*inv(1+a*a)
        qm = ((1-b)**2+a*a)*inv((1+b)**2+a*a)
        qp = (1-b)**2*inv((1+b)**2)
        require("P4", qp < qm < 1 and (qc < 1) == (x < 2))
        if (x, g) == (1, F(1, 10)):
            require("P4", qc == F(1, 401) < qp == F(1, 9) < qm == F(101, 901) < F(1, 8))
        if x == 2:
            require("P4", qp == 0 and qc == 1)
    note("P4", explicit_sq=F(1, 401), pade_sq=F(1, 9), midpoint_sq=F(101, 901),
         exp2_upper=upper)


def nearest(x, levels, signed=False):
    y = x*levels+F(1, 2)
    return F(max(-levels, min(levels-int(signed), y.numerator//y.denominator)), levels)


def quantization():
    L = 127
    raw = F(3, 4*L*L)
    a8 = (3-F(1, 4*L+1))*F(1, 4*L*L)
    require("Q1", raw-F(465, 10**7) == F(3, 32258000000))
    require("Q1", a8 < F(465, 10**7) < raw)
    require("Q1", {i*i % 4 for i in range(-255, 256, 2)} == {1} and 3 % 4 != 0)
    for L, signed, e2, b, w in [(127, False, a8, F(7, 1000), F(12, 1000)),
                                (32768, True, F(3, 32768**2), F(2, 32768), F(2, 32768))]:
        require("Q1", e2 < b*b-b**4*F(1, 4) and F(2, L*L) < w*w)
        require("Q1", b+w < F(3, 5) and D(F(1, 2), 0) == F(5, 8))
        require("Q1", nearest(F(1), L, signed) == 1-F(int(signed), L))
        # Tangent-ray extremizer for norm-ball bound with epsilon=3/5.
        x, y = [1, 0], [F(16, 25), F(12, 25)]
        require("Q1", dist2(x, y) == F(9, 25) and dist2(x, [F(4, 5), F(3, 5)]) == F(2, 5))
        for j, k in product(range(-8, 9), repeat=2):
            z = G(F(j, 8), F(k, 8))
            s = hop(1, z)
            t = [nearest(u, L, signed) for u in s]
            require("Q1", dist2(s, t) <= e2 and norm2(t) > 0)
            # Compare chord after exact normalization without taking an irrational square root.
            require("Q1", dot(s, t) > 0 and dot(s, t)**2 > (1-b*b*F(1, 2))**2*norm2(t))
            if sq(z) <= 1:
                a = G(F(3, 10), F(2, 5))
                aq = G(nearest(a.x, L, signed), nearest(a.y, L, signed))
                s0, s1 = hop(1, a*z), hop(1, aq*z)
                require("Q2", s0[2] >= F(3, 5) and dist2(s0, s1) <= F(2, L*L))
                tq = [nearest(u, L, signed) for u in s1]
                require("Q2", tq[2] > 0 and dot(s0, tq)**2 >
                        (1-(b+w)**2*F(1, 2))**2*norm2(tq))
        tiny = F(1, 8*L)
        plus_ray, minus_ray = hop(1, tiny), hop(1, -tiny)
        require("Q3", plus_ray != minus_ray and
                [nearest(v, L, signed) for v in plus_ray] ==
                [nearest(v, L, signed) for v in minus_ray])
        for n in range(1, 25):
            q, err = F(4, 5), b+w
            require("Q2", sum(q**i*err for i in range(n)) == 5*err*(1-q**n) < 5*err)
    require("Q3", nearest(F(1, 2**17), 32768, True) == 0)
    require("Q3", nearest(1-F(1, 2**17), 32768, True) == 1-F(1, 32768))
    require("Q3", nearest(F(3, 4*127), 127) == F(1, 127))
    # Rounding an intermediate state breaks affine reassociation.
    v = F(1, 127)
    require("Q3", nearest(F(3, 5)*nearest(F(3, 5)*v, 127), 127) == v
            and nearest(F(9, 25)*v, 127) == 0)
    require("Q3", round(F(3, 5))**2+round(F(4, 5))**2 == 2)
    for m in [1, 2, 7]:
        v = [1, 0, 0]*m
        require("Q3", len(v)*max(map(sq, v)) == 3*norm2(v))
    # Multiplication with exact factors, one additive error per substep.
    x, e, eta = F(1), F(0), F(1, 32768)
    for n in range(1, 18):
        x = x*F(1, 2)
        e = e*F(1, 2)+eta
        require("Q3", x == F(1, 2**n) and e <= n*eta and e == 2*eta*(1-x))
    require("Q3", F(2, 7**2) < F(203, 1000)**2 and F(210, 1000) < F(3, 5))
    # Wedge bound on absolute perturbations when true norm is above the floor.
    r = F(1, 2)
    for u, e in [([0, F(1, 8)], [F(1, 32), 0]), ([1, G(0, r)], [G(r, 0), -r])]:
        v = [x+y for x, y in zip(u, e, strict=True)]
        require("Q3", norm2(e) < norm2(u) and dist2(hop(*u), hop(*v))*norm2(u) <= 4*norm2(e))
    note("Q1", parity_squared=a8, excess=raw-F(465, 10**7))
    note("Q2", hemisphere_error_upper_W8A8=F(19, 200), hemisphere_error_upper_Q115=F(20, 32768))


def real_phase():
    z = G(F(-7, 25), F(24, 25))
    j = real([[G(0, 1)]])
    r = F(1, 2)
    v = [F(3, 5), F(4, 5)]
    rot = real([[z]])
    flip = diag([-1, 1])
    c = axis(v, 2)
    require("R1", mm(c, flip) == rot and mm(rot, j) == mm(j, rot) and mm(adj(rot), rot) == eye(2))
    a, b = diag([-r, 1]), diag([1, r])
    goal = scale(r, rot)
    require("R1", mm(c, b, a) == goal and mm(adj(goal), goal) == scale(r*r, eye(2)))
    require("R1", det(sub(eye(2), goal)) != 0)
    center, x = [2, -3], [4, 1]
    start = [u*F(2, 3) for u in x]
    cur = start
    for h in [a, b, c]:
        cur = [s+t for s, t in zip(mv(h, cur), mv(sub(eye(2), h), center), strict=True)]
    require("R1", cur == [s+t for s, t in zip(mv(goal, start), mv(sub(eye(2), goal), center), strict=True)])
    u = [F(3, 5), G(0, F(4, 5))]
    h = axis(u, 1-r*z)
    k = axis([1, 0], G(1, 1))
    J = real(diag([G(0, 1)]*2))
    require("R1", real(mm(k, h)) == mm(real(k), real(h)) and mm(J, real(h)) == mm(real(h), J))
    require("R1", det(real(h)) == sq(det(h)) == r*r)
    for s, t, axis2 in product([r, -r, 1, -1, F(1, 4)], [r, -r, 1, -1, F(1, 4)],
                               [[1, 0], [0, 1], v, [F(5, 13), F(12, 13)]]):
        f, g = diag([s, 1]), axis(axis2, 1-t)
        p = mm(g, f)
        require("R1", p != goal)
        if mm(adj(p), p) == scale(r*r, eye(2)):
            require("R1", mm(g, g) == diag([r*r*inv(s*s), r*r]) and mm(f, g) == p)
    # Uncoupled vs tied kicks. Period sweep uses exact cosine data for sixth roots.
    for r in [F(1, 2), F(9, 10), F(99, 100)]:
        for a in [r, -r, r*z]:
            require("R2", a*3+(1-a)*3 == 3 and (1-a)*inv(1-a) == 1)
            require("R2", a*inv(1-a)+1 == inv(1-a))
        require("R2", inv(1-r*r)*inv(inv(1+r)) == inv(1-r))
        require("R2", inv(1-r)*inv(inv(1+r)) == (1+r)*inv(1-r))
        for n in range(3, 27):
            require("R2", (-r)**n < r*r and r**n < r*r)
    for r in [F(1, 2), F(9, 10)]:
        cs = [1, F(1, 2), F(-1, 2), -1, F(-1, 2), F(1, 2)]
        den = [1-2*r**n*cs[n % 6]+r**(2*n) for n in range(1, 49)]
        if r == F(1, 2):
            require("R2", den[0] == F(3, 4) < den[5] == F(3969, 4096))
        else:
            require("R2", den[5] < F(3, 4) and den.index(min(den)) == 5)
        require("R2", all(x > den[5] for x in den[6:]))
    note("R2", period1_denom_sq=F(3, 4), period6_denom_sq=F(3969, 4096), tied_selectivity=1)
    # Changing the spacing is different even for a positive scalar leak.
    require("R2", inv(1-F(1, 2)) > inv(1-F(1, 4)) and inv(1-F(1, 4)) > inv(1+F(1, 2)))
    # Carrier change and aliasing, equal release time and equal counts.
    i = G(0, 1)
    require("R3", -F(9, 10)*parts(G(F(3, 5), F(4, 5)))[1] == F(-18, 25)
            and parts(i**2)[1] == 0)
    require("R3", i*z*bar(i) == z and hop(i, i*z) == hop(1, z))
    frames = diag([i, -i])
    swap = [[0, 1], [1, 0]]
    require("R3", mm(adj(frames), swap, frames) == scale(-1, swap))
    def trace(slots):
        y = 0
        for t in range(5):
            y = i*y+int(t in slots)
        return y
    require("R3", trace([0, 4]) == 2 and trace([2, 4]) == 0)
    require("R3", trace([0, 2]) == trace([1, 3]) == 0)
    for slots in combinations(range(5), 2):
        require("R3", trace(slots) == sum(i**(4-t) for t in slots))
    require("R3", G(0, 1)**4 == 1 and G(0, 1)**2 == -1)
    # An aliased two-carrier bank cannot distinguish slots at identical phasor phase.
    require("R3", (i**0, (-1)**0) == (i**4, (-1)**4))
    # SU(2) order control with projectively distinct outputs.
    a, b = diag([z, bar(z)]), [[F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]]
    require("R3", det(a) == det(b) == 1 and hop(*mv(mm(a, b), [1, 0])) != hop(*mv(mm(b, a), [1, 0])))


def strip():
    alpha, gamma, q = F(3, 20), F(4, 20), F(4, 5)
    c = G(alpha, gamma)
    t = sq(c)
    out = {}
    for n in [6, 8, 12]:
        d, k = n-1, n//2
        lap = matrix(n, n, lambda i, j: (1+int(0 < i < d)) if i == j else -int(abs(i-j) == 1))
        m = sub(eye(n), scale(c, lap))
        a, b = scale(q, mm(m, m)), scale(q, mm(adj(m), m))
        pure = sub(eye(n), scale(alpha, lap))
        z = scale(q, mm(pure, pure))
        require("G1", 4*t <= 2*alpha and mm(m, adj(m)) == mm(adj(m), m))
        require("G1", all(parts(v)[0] >= 0 and parts(v)[1] == 0 for row in b for v in row))
        require("G1", all(mv(op, [1]*n) == [q]*n for op in [a, b, z]))
        left = right = eye(n)
        for step in range(1, k+1):
            left, right = mm(a, left), mm(b, right)
            require("G1", mm(adj(left), left) == mm(adj(right), right))
            if step < k:
                require("G1", left[d][0] == right[d][0] == 0)
        phi = c**d*(n-2*d*c)
        null = t**k*(n*alpha*inv(t)-2*d)
        require("G2", left[d][0] == q**k*phi and right[d][0] == q**k*null)
        require("G2", path([z]*k, n)[d][0] == q**k*alpha**d*(n-2*d*alpha))
        require("G2", sq(phi)-null**2 == n*n*gamma**2*t**(n-2) > 0)
        require("G2", (phi.x > null) == (n == 8) and (phi.x < 0) == (n != 8))
        out[str(n)] = [int(phi.x*20**n), int(null*20**n)]
        require("G2", out[str(n)] == [phi.x*20**n, null*20**n])
    note("G2", signed_numerators=out)


def memory():
    e, f, k = [1, 0], [0, 1], [F(3, 5), F(4, 5)]
    for keys in [[e, k], [e, e], [e, f], [f, k, e, f], [k, f, e], [e, [0, G(0, 1)], k]]:
        hs = [axis(v, 1) for v in keys]
        p = path(hs, 2)
        cols = [mv(path(hs[j+1:], 2), u) for j, u in enumerate(keys)]
        require("M1", plus(*(outer(u) for u in cols)) == sub(eye(2), mm(p, adj(p))))
        for j, u in enumerate(keys):
            row = [dot(list(map(bar, u)), v) for v in cols]
            require("M1", norm2(row) == 1-norm2(mv(adj(p), u)))
            mse, power = 0, 0
            for vals in product([-1, 1], repeat=len(keys)):
                s = [0, 0]
                for h, key, v in zip(hs, keys, vals, strict=True):
                    s = [a+v*b for a, b in zip(mv(h, s), key, strict=True)]
                y = dot(list(map(bar, u)), s)
                require("M1", y == dot(row, vals))
                mse += sq(y-vals[j])
                power += sq(y)
            require("M1", power == 2**len(keys)*norm2(row))
            require("M1", mse == 2**len(keys)*(1+norm2(row)-2*parts(row[j])[0]))
            if j == 0 and len(keys) == 2:
                a = dot(e, keys[1])
                require("M1", row == [1-a*a, a])
                if keys[1] == k:
                    require("M1", sq(row[0])*inv(sq(row[1])) == F(256, 225))
    # Full sequence of mixed gates, including scalar decay and a zero key.
    gates = [F(1, 2), G(1, F(-2, 5)), 1, F(2, 3)]
    keys = [e, k, [0, 0], f]
    vals = [3, -1, 7, G(2, 1)]
    hs = [axis(u, g) for u, g in zip(keys, gates, strict=True)]
    x0 = [1, 2]
    x = [v*F(2, 3) for v in x0]
    for g, u, h, v in zip(gates, keys, hs, vals, strict=True):
        x = [a+g*r*v for a, r in zip(mv(h, x), u, strict=True)]
    cols = [mv(path(hs[j+1:], 2), [g*r for r in u])
            for j, (u, g) in enumerate(zip(keys, gates, strict=True))]
    bias = mv([list(row) for row in zip(*cols, strict=True)], vals)
    linear = mv(scale(F(2, 3), path(hs, 2)), x0)
    require("M1", x == [a+b for a, b in zip(bias, linear, strict=True)])
    # A rank-two projection on three addresses saturates the Frobenius lower bound.
    p = sub(eye(3), scale(F(1, 3), outer([1, 1, 1])))
    require("M4", mm(p, p) == p and det(p) == 0 and sum(norm2(row) for row in sub(eye(3), p)) == 1)
    require("M4", mv([[1, 0]], mv([[0, 1], [1, 0]], [0, 1])) == [1])
    # Additive cross-talk and explicit nonselective exponential mode.
    require("M4", sum(dot(e, u)**2 for u in [e, f])*F(1, 2) == F(1, 2))
    require("M4", dot([F(1, 2), 1], [2, -1]) == 0)
    # Arbitrary independent value retrieval with nonorthogonal keys by a dual read/write.
    keys = [[1, F(3, 5)], [0, F(4, 5)]]
    require("M1", mm([[1, F(-3, 4)], [0, F(5, 4)]], keys) == eye(2))
    # Stationary second moments, independent isotropic non-axis keys.
    iso = [k, [-k[1], k[0]]]
    for beta in [F(1), F(1, 2)]:
        c = beta*inv(2-beta)
        hs = [axis(u, beta) for u in iso]
        require("M2", scale(F(1, 2), plus(*hs)) == scale(1-beta*F(1, 2), eye(2)))
        for h, u in zip(hs, iso, strict=True):
            require("M2", plus(scale(c, mm(h, adj(h))), scale(beta*beta, outer(u))) == scale(c, eye(2)))
        for lag in range(5):
            signal = sum(dot(e, mv(path(word, 2), e))*beta for word in product(hs, repeat=lag))
            require("M2", signal == 2**lag*beta*(1-beta*F(1, 2))**lag)
    for d, lag in product([2, 3, 4], range(5)):
        total = d**lag
        hits = sum(0 not in word for word in product(range(d), repeat=lag))
        p = F(d-1, d)**lag
        require("M3", hits == total*p)
        require("M3", 2*(total-hits) == total*(2-2*p))
        if lag < 3:
            words = list(product(range(d), repeat=lag))
            require("M3", sum(0 in a and 0 in b for a, b in product(words, repeat=2)) ==
                    (1-p)**2*total**2)
    d = 64
    nmax = max(n for n in range(1, 101) if 2*(1-F(63, 64)**(n-1)) <= F(1, 10))
    require("M3", nmax == 4 and F(63, 64)**63 < F(3, 8))
    require("M3", F(63, 64)**8191 < F(1, 2**180))
    # Delayed eviction of a target with recent W bindings stored separately.
    for w in range(4):
        for length in range(1, 6):
            alive = 0
            for suffix in product(range(2), repeat=length-1):
                stream = (0,)+suffix
                older = stream[:max(0, length-w)]
                alive += int(not older or 0 not in older[1:])
            require("M3", F(alive, 2**(length-1)) == F(1, 2)**max(0, length-1-w))
    # Rank of concatenated features, and a provable collision under a one-mode average.
    require("M4", det([[1, 1], [F(1, 2), 1]]) == F(1, 2))
    require("M4", dot([1, 1], [1, -1]) == 0 and 16**8192 == 2**32768)
    require("M4", 64*32*8 < 8192*4 and 8*4 == 32)
    note("M3", hash64_MSE_tenth_Nmax=nmax, survival64=F(63, 64)**63)


def info(rows, x, y, z):
    # exp(N I(x;y|z)) as a rational product, logs never evaluated.
    xyz = Counter((x(r), y(r), z(r)) for r in rows)
    xz, yz, zz = (Counter(f(r) for r in rows) for f in
                  (lambda r: (x(r), z(r)), lambda r: (y(r), z(r)), z))
    p = F(1)
    for (a, b, c), n in xyz.items():
        p *= F(n*zz[c], xz[a, c]*yz[b, c])**n
    return p


def constant(_):
    return 0


def table_laws():
    # Exhaust all four-sample binary X,Y,E multisets and deterministic Z(Y,E).
    x, y, e = (lambda r: r[0]), (lambda r: r[1]), (lambda r: r[2])
    raw = lambda r: r[1:]
    positive, zero = 0, 0
    log_bounds = {}
    for rows in combinations_with_replacement(product(range(2), repeat=3), 4):
        src = info(rows, x, e, y)*info(rows, x, y, constant)
        for bits in product(range(2), repeat=4):
            def z(r):
                return bits[2*y(r)+e(r)]
            gap = info(rows, x, raw, z)
            require("I1", gap >= 1 and src == gap*info(rows, x, z, constant))
            weights = Counter(raw(r) for r in rows)
            bins = Counter(z(r) for r in rows)
            residual, smallest = F(0), F(1)
            for s, w in weights.items():
                p = F(sum(x(r) for r in rows if raw(r) == s), w)
                code = bits[2*s[0]+s[1]]
                q = F(sum(x(r) for r in rows if z(r) == code), bins[code])
                residual += w*2*(p-q)**2
                if 0 < q < 1:
                    smallest = min(smallest, q, 1-q)
            # Exact rational enclosures for log(gap) by the atanh series.
            if gap not in log_bounds:
                t = (gap-1)*inv(gap+1)
                lo = 2*sum(t**i*F(1, i) for i in range(1, 96, 2))
                hi = lo+2*t**97*inv(97*(1-t*t))
                log_bounds[gap] = lo, hi
            lo, hi = log_bounds[gap]
            require("S5", residual <= lo <= hi <= residual*inv(smallest))
            require("I1", (residual == 0) == (gap == 1))
            positive += int(gap > 1)
            zero += int(gap == 1)
    note("I1", positive_gap=positive, zero_gap=zero)
    note("S5", distinct_exponential_ratios=len(log_bounds), terms=48)
    bits = list(product(range(2), repeat=2))
    parity = lambda r: r[0] ^ r[1]
    require("I2", info(bits, x, y, parity) == 16 and info(bits, x, y, lambda r: (y(r), parity(r))) == 1)
    require("I2", info(bits, x, parity, y) == 16 and info(bits, x, parity, constant) == 1)
    require("I2", info(bits, parity, x, constant) == 1 and info(bits, parity, parity, constant) == 16)
    require("I2", len({(parity(r), y(r)) for r in bits}) == 4)
    require("I2", info(bits, x, x, constant) == 16 and info(bits, x, constant, constant) == 1)
    majority = [(1, 0)]*3+[(0, 0)]+[(1, 1)]*2+[(0, 1)]*2
    require("I2", info(majority, x, y, constant) > 1 and min(3, 1)+min(2, 2) == min(5, 3))
    require("I2", min(99, 0) == 0 and F(min(99, 1), 100) == F(1, 100))
    # Signed coordinates, real isometry and lossy coisometry.
    q = [[F(3, 5), 0], [F(4, 5), 0], [0, 1]]
    p = mm(q, adj(q))
    require("I3", mm(adj(q), q) == eye(2) and p != eye(3) and mm(p, p) == p)
    require("I3", mv(adj(q), [4, -3, 0]) == [0, 0])
    require("I3", 256*8 == 2048 < 384*8 < 768*8 and 1536-384 == 1152)
    signs = list(product([-1, 1], repeat=2))
    require("I3", info(signs, x, lambda r: tuple(mv(q, r)), constant) == 16)
    require("I3", info(signs, x, lambda r: sq(mv(q, r)[0]), constant) == 1)
    require("I3", info(signs, x, lambda r: r[0]+r[1], constant) == 4)
    # Implementation evidence arithmetic and a nonlinear counterexample to the residual inference.
    require("I4", all(a < b for a, b in zip([100375, 100417, 100373, 100560],
                                            [100548, 100797, 100580, 100712], strict=True)))
    require("I4", F(48, 100)**2 == F(144, 625) and 72*1024 == 73728)
    for d in range(1, 6):
        rows = list(product([-1, 1], repeat=d))
        chars = [[prod_at(r, mask) for r in rows] for mask in range(2**d)]
        require("I5", mm(chars, adj(chars)) == scale(2**d, eye(2**d)))
        if d == 2:
            require("I4", chars[-1] == [a*b for a, b in rows] and norm2(chars[-1]) == 4)
    for d in [1, 2, 3]:
        guards = {tuple(1-v for v in table) for table in product([0, 1], repeat=2**d)}
        require("I5", len(guards) == 2**(2**d))
    for n in range(1, 22):
        p = F(2**n, 1+2**n)
        for m in range(n):
            require("I6", p > F(2**m, 1+2**m) and 2**(m-m) == 1 < 2**(n-m))
    # Current posterior uniform, continuation O=0 distinguishes previous stored S.
    require("I6", {F(sum(x(r) for r in bits if y(r) == s), 2) for s in (0, 1)} == {F(1, 2)})
    require("I6", [(y(r), x(r)) for r in bits if parity(r) == 0] == [(0, 0), (1, 1)])


def prod_at(row, mask):
    out = 1
    for j, x in enumerate(row):
        if mask & (1 << j):
            out *= x
    return out


def schur():
    a, b, c = F(1001, 10), 100, F(1001, 10)
    cov = [[a, b], [b, c]]
    mu = [1, 0]
    best = [c*inv(det(cov)), -b*inv(det(cov))]
    naive = [inv(a), 0]
    gap = [best[0]-naive[0], best[1]]
    require("S1", mv(cov, best) == mu and dot(gap, mv(cov, gap)) == best[0]-naive[0])
    require("S1", best[0]*inv(naive[0]) == F(1002001, 2001))
    require("S1", best[0] == F(10010, 2001) and naive[0] == F(10, 1001))
    rot = [[F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]]
    require("S1", mv(mm(rot, cov, adj(rot)), mv(rot, best)) == mv(rot, mu))
    # Rank-one positive update, inverse and generating coefficient.
    ci = scale(inv(det(cov)), [[c, -b], [-b, a]])
    u = [2, -1]
    v = mv(ci, u)
    for w in [F(1, 3), F(2)]:
        new = plus(cov, scale(w, outer(u)))
        ci2 = sub(ci, scale(w*inv(1+w*dot(u, v)), outer(v)))
        require("S1", mm(new, ci2) == eye(2) and det(new) == det(cov)*(1+w*dot(u, v)))
        require("S1", det(new)-det(cov) == w*dot(u, mv(sub(scale(a+c, eye(2)), cov), u)))
    note("S1", pre=best[0], post=naive[0], ratio=best[0]*inv(naive[0]))
    pts = list(product([-1, 1], repeat=2))
    p = [[F(int(x == z), 2) for z, _ in pts] for x, _ in pts]
    for alpha, beta in [(F(1, 2), F(3, 4)), (F(1, 2), 0), (F(1, 2), F(1, 2))]:
        op = [[(1+alpha*x*z)*(1+beta*y*w)*F(1, 4) for z, w in pts] for x, y in pts]
        require("S2", mm(sub(eye(4), p), op, p) == scale(0, eye(4)))
        for mask, eig in enumerate([1, alpha, beta, alpha*beta]):
            f = [prod_at(row, mask) for row in pts]
            require("S2", mv(op, f) == [eig*s for s in f])
        if beta > alpha:
            require("S2", beta-alpha == F(1, 4) and sum((x-y)**2 for x, y in pts) == 8)
    # One-hot code bins with nonuniform weights. Schur vs residual vs pair sum vs streaming.
    weights = [1, 2, 4, 3, 5]
    w = diag(weights)
    labels = [0, 1, 0, 1, 0]
    m = [eye(2)[i] for i in labels]
    mi = diag([F(1, 10), F(1, 5)])
    proj = mm(m, mi, adj(m), w)
    require("S3", mm(proj, proj) == proj and mm(adj(proj), w) == mm(w, proj))
    for f in [m, [[F(i, 4), 1-F(i, 4)] for i in range(5)], [[1, i % 2, i // 2] for i in range(5)]]:
        cross = mm(adj(m), w, f)
        sch = sub(mm(adj(f), w, f), mm(adj(cross), mi, cross))
        res = sub(f, mm(proj, f))
        require("S3", sch == mm(adj(res), w, res) and (sch == scale(0, sch)) == (f == mm(proj, f)))
        dim = len(f[0])
        scatter = scale(0, eye(dim))
        pair = scale(0, eye(dim))
        bins = {}
        for i, (row, z, mass) in enumerate(zip(f, labels, weights, strict=True)):
            n, mean = bins.get(z, (0, [0]*dim))
            diff = [r-v for r, v in zip(row, mean, strict=True)]
            scatter = plus(scatter, scale(F(n*mass, n+mass), outer(diff)))
            bins[z] = n+mass, [F(n*v+mass*r, n+mass) for r, v in zip(row, mean, strict=True)]
            for j in range(i):
                if labels[j] == z:
                    delta = [r-v for r, v in zip(row, f[j], strict=True)]
                    pair = plus(pair, scale(mass*weights[j]*mi[z][z], outer(delta)))
        require("S3", sch == scatter == pair)
    # Composition of defects and an injective contraction.
    x = [[2, 1], [3, 2]]
    a, b = diag([F(3, 5), 1]), axis([F(3, 5), F(4, 5)], F(1, 2))
    def loss(h, v):
        return mm(adj(v), sub(eye(2), mm(adj(h), h)), v)
    require("S4", loss(mm(b, a), x) == plus(loss(a, x), loss(b, mm(a, x))))
    require("S4", loss(a, x) == mm(adj(x), diag([F(16, 25), 0]), x) and det(loss(a, x)) == 0)
    require("S4", det(a) != 0 and loss(a, x) != scale(0, eye(2)))
    iso = a+[[F(4, 5), 0]]
    require("S4", mm(adj(iso), iso) == eye(2))


def board():
    pts = list(product(range(8), repeat=2))
    perms, chars = [], []
    for f, t in product(range(2), range(4)):
        p = []
        for x, y in pts:
            for _ in range(t):
                x, y = 7-y, x
            p.append(8*x+(7-y if f else y))
        perms.append(p)
        chars.append([1, (-1)**f, (-1)**t, (-1)**(t+f), 0 if f else [2, 0, -2, 0][t]])
    fixed = [sum(i == j for i, j in enumerate(p)) for p in perms]
    require("D1", fixed == [64, 0, 0, 0, 0, 8, 0, 8])
    mult = [F(dot(fixed, v), 8) for v in adj(chars)]
    require("D1", mult == [10, 6, 6, 10, 16] and norm2(mult) == F(norm2(fixed), 8) == 528)
    cost = sum(m**3 for m in mult)
    require("D1", F(64**3, cost) == F(2048, 51) and F(64**3, cost+16**3) == F(2048, 83))
    orbit = [min(p[i] for p in perms) for i in range(64)]
    v = [sum(c[1]*int(p[1] == i) for p, c in zip(perms, chars, strict=True)) for i in range(64)]
    require("D1", len(set(orbit)) == 10 and norm2(v) == 8)
    for s in set(orbit):
        require("D1", sum(v[i] for i in range(64) if orbit[i] == s) == 0)
    for p, c in zip(perms, chars, strict=True):
        require("D1", [v[i] for i in p] == [c[1]*z for z in v])
    def stencil(i, j):
        a, b = pts[i]
        x, y = pts[j]
        d = (x-a)**2+(y-b)**2
        return {0: -20, 1: 4, 2: 1}.get(d, 0)
    lap = matrix(64, 64, stencil)
    require("D2", F(sum(lap[0]), 6) == F(-11, 6) and sum(lap[9]) == 0)
    for p in perms:
        require("D2", all(lap[i][j] == lap[p[i]][p[j]] for i in range(64) for j in range(64)))
    for u, w, den, val in [(2, 0, -2, -1), (4, 0, 24, F(1, 12)), (2, 2, 4, F(1, 6))]:
        require("D2", sum(F(lap[9][j]*(x-1)**u*(y-1)**w, 6*den) for j, (x, y) in enumerate(pts)) == val)
    require("D2", all(i == j or lap[i][j] == 0 or (x % 2, y % 2) != (a % 2, b % 2)
                      for i, (x, y) in enumerate(pts) for j, (a, b) in enumerate(pts)))
    # Noncommuting colored shears break order. Reynolds symmetrization commutes.
    a, b = [[1, 1], [0, 1]], [[1, 0], [1, 1]]
    flip = [[0, 1], [1, 0]]
    h = [[1, F(1, 2)], [0, 1]]
    step = mm(h, b, h)
    require("D2", mm(flip, a, flip) == b and mm(flip, step, flip) != step)
    mean = scale(F(1, 2), plus(step, mm(flip, step, flip)))
    require("D2", mm(flip, mean) == mm(mean, flip))
    require("D2", norm2([F(1, 2), F(1, 2), 0]) == F(1, 2))
    # Taylor coefficients of the four-color palindromic composition in free letters.
    series = {(): F(1)}
    for idx in [0, 1, 2, 3, 3, 2, 1, 0]:
        new = Counter()
        for word, coeff in series.items():
            for k in range(3-len(word)):
                new[word+(idx,)*k] += coeff*F(1, 2**k*factorial(k))
        series = new
    for length in [0, 1, 2]:
        for word in product(range(4), repeat=length):
            require("D2", series[word] == F(1, factorial(length)))
    note("D1", multiplicities=[int(x) for x in mult], dimension=528, orbit_count=10)
    x = [[1, 2], [0, 1], [1, 1]]
    invariant = [[1, 0], [0, 1], [0, 0]]
    mirror = diag([-1, 1])
    xm = mm(x, mirror)
    require("D3", mm(x, adj(x)) == mm(xm, adj(xm)))
    require("D3", det(mm(adj(x), x)) == det(mm(adj(xm), xm)) != 0)
    require("D3", det(mm(adj(invariant), x)) == -det(mm(adj(invariant), xm)) == 1)
    require("D3", det(mm(scale(0, adj(invariant)), x)) == 0)
    frame, so = [[1, 0], [0, 1], [0, 0]], diag([-1, 1, -1])
    require("D3", det(so) == 1 and mm(so, frame) == mm(frame, mirror))
    def cross(x, y):
        return [x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)]
    for r in [so, diag([-1, 1, 1])]:
        s, f = [1, 2, 3], [2, -3, 4]
        require("D3", cross(mv(r, s), mv(r, f)) == [det(r)*z for z in mv(r, cross(s, f))])


def canonical(values):
    tab = {}
    return tuple(tab.setdefault(v, len(tab)) for v in values)


def successors(trans, labels):
    return tuple(tuple(labels[t[i]] for t in trans) for i in range(len(labels)))


def minimize(trans, labels):
    old = canonical(labels)
    while True:
        new = canonical(zip(old, successors(trans, old), strict=True))
        if new == old:
            return new
        old = new


def levels(trans, n, horizon):
    row = tuple(range(n))
    result = [row]
    for _ in range(horizon):
        row = canonical(successors(trans, row))
        result.append(row)
    return result


def ages(span, q):
    ds = []
    while span:
        ds.append(span)
        span = (span*q.numerator)//q.denominator
    return ds


def apply_word(trans, i, word):
    for a in word:
        i = trans[a][i]
    return i


def lattice_embedding(t, span, q):
    ds = ages(span, q)
    lev = levels(t, len(t[0]), len(ds))
    core = lev[-1]
    codes = [[] for _ in t[0]]
    for j, distance in enumerate(reversed(ds)):
        names = {}
        for parent, child in zip(lev[j+1], lev[j], strict=True):
            children = names.setdefault(parent, {})
            children.setdefault(child, len(children))
        width = (max(map(len, names.values()))-1).bit_length()
        for i, w in enumerate(codes):
            index = names[lev[j+1][i]][lev[j][i]]
            w.extend(distance*((index >> k) & 1) for k in range(width))
    def sep(i, j):
        return max((abs(x-y) for x, y in zip(codes[i], codes[j], strict=True)), default=0)
    for i, j in combinations(range(len(core)), 2):
        if core[i] != core[j]:
            continue
        m = next(k for k, row in enumerate(lev) if row[i] == row[j])
        require("B5", 0 < sep(i, j) == ds[len(ds)-m] <= span)
        for step in t:
            require("B5", core[step[i]] == core[step[j]] and sep(step[i], step[j]) <= q*sep(i, j))
    # Finite-width packing obstruction, one representative for each finer class.
    threshold = 1
    for row in lev[:-1]:
        for c in set(core):
            groups = {row[i] for i, ci in enumerate(core) if ci == c}
            require("B5", len(groups) <= (1+span//threshold)**len(codes[0]))
        threshold = (threshold*q.denominator+q.numerator-1)//q.numerator
    require("B5", threshold > span)


def machine():
    # Exhaust every three-state binary transition system, every binary output.
    states = tuple(range(3))
    maps = list(product(states, repeat=3))
    partitions = set(canonical(row) for row in maps)
    words = list(product(range(2), repeat=2))
    allwords = [(), (0,), (1,)]+words
    census = Counter()
    for t in product(maps, repeat=2):
        paths = {w: tuple(apply_word(t, i, w) for i in states) for w in allwords}
        for outputs in product(range(2), repeat=3):
            ref = canonical(tuple(outputs[paths[w][i]] for w in allwords) for i in states)
            require("B1", minimize(t, outputs) == ref)
        for span, rate in [(3, F(1, 2)), (4, F(2, 3)), (1, F(1, 2))]:
            lattice_embedding(t, span, rate)
        lev = levels(t, 3, 3)
        require("B2", lev[2] == lev[3])
        for k in range(3):
            eq = canonical(tuple(path[i] for w, path in paths.items() if len(w) == k) for i in states)
            require("B2", eq == lev[k] and canonical(zip(eq, successors(t, eq), strict=True)) == eq)
        # Independent enumeration of admissible base partitions for H=2.
        valid = []
        for p in partitions:
            if all(p[i] != p[j] or (all(row[i] == row[j] for row in successors_by_letter(t, p))
                   and all(paths[w][i] == paths[w][j] for w in words)) for i, j in combinations(states, 2)):
                valid.append(len(set(p)))
        r = lev[2]
        require("B2", min(valid) == len(set(r)))
        census[len(set(r))] += 1
        # Ultrametric transient codes on E2 blocks via one-hots.
        codes = [eye(3)[i]+eye(3)[lev[1][i]]*3 for i in states]
        for i, j in combinations(states, 2):
            if r[i] == r[j]:
                delta = dist2(codes[i], codes[j])
                require("B2", delta == (2 if lev[1][i] == lev[1][j] else 8))
                for row in t:
                    require("B2", 4*dist2(codes[row[i]], codes[row[j]]) <= delta)
        # Generic shift with delayed protected code. Also reconstruct at startup.
        for i in states:
            for word in allwords:
                s, window = i, []
                for a in word:
                    window = [(r[s], a)]+window[:1]
                    s = t[a][s]
                start = i if len(window) < 2 else r.index(window[-1][0])
                require("B3", apply_word(t, start, [a for _, a in reversed(window)]) == s)
        # A known event's reversible garbage label can be a fiber index.
        for row in t:
            tags = [row[:i].count(row[i]) for i in states]
            require("B3", len(set(zip(row, tags, strict=True))) == 3 and
                    max(tags)+1 == max(Counter(row).values()))
    note("B2", three_state_census=dict(sorted(census.items())))
    require("B3", ages(3, F(2, 3)) == [3, 2, 1])
    require("B3", ages(2, F(3, 4)) == [2, 1] and 2*F(3, 4)**2 >= 1)
    # Contraction of the reachable shift grid, for every pair of levels per age.
    for span, q in product([1, 2, 3, 7, 254, 255, 65535], [F(1, 2), F(2, 3), F(3, 4)]):
        ds = ages(span, q)
        for a, b in zip(ds, ds[1:]+[0], strict=True):
            require("B3", b <= q*a < b+1 and 0 <= b < a)
        if q == F(1, 2):
            require("B3", len(ds) == span.bit_length())
    delay(12)
    for span in [3, 7, 15]:
        t = tuple(tuple((i*2+a) % 16 for i in range(16)) for a in [0, 1])
        lattice_embedding(t, span, F(1, 2))
    # A bounded perturbation of a contraction can preserve adjacent lattice points.
    require("B5", nearest(F(3, 4*127), 127) == F(1, 127) and nearest(F(0), 127) == 0)
    require("B5", all(2**(m-1) <= 2**m-1 < 2**m for m in [8, 16]))
    # Counterexample to replacing a delayed class by today's class.
    t = ((1, 2, 2), (0, 0, 0))
    eq = levels(t, 3, 1)[1]
    require("B3", eq == (0, 1, 1) and eq[t[0][0]] == eq[t[0][1]] and t[0][0] != t[0][1])


def successors_by_letter(trans, p):
    return [tuple(p[i] for i in t) for t in trans]


def delay(n):
    # Top bit is p. Low n bits are x1..xn (oldest most significant).
    bit = 1 << n
    size = 2*bit
    t = [tuple((s & bit) ^ (u*bit) ^ ((2*s+a) % bit) for s in range(size))
         for u, a in product([0, 1], repeat=2)]
    read = tuple((s//bit) ^ ((s >> (n-1)) & 1) for s in range(size))
    require("B4", len(set(minimize(t, read))) == size)
    rows = levels(t, size, 16)
    curve = [len(set(row)) for row in rows]
    require("B4", curve == [2**(1+max(0, n-k)) for k in range(17)])
    for bits in [8, 16]:
        h = min(bits, n)
        low = 1 << (n-h)
        def protected(s):
            return (s//bit, s % low)
        require("B4", rows[bits] == canonical(protected(s) for s in range(size)))
        def transient(s):
            return tuple(-((s >> (n-h+k)) & 1)*(1 << (bits-1-k)) for k in range(h))
        for s in range(size):
            p, suffix = protected(s)
            w = transient(s)
            require("B4", (p ^ int(w[-1] != 0)) == read[s])
            for j, step in enumerate(t):
                u, a = divmod(j, 2)
                fresh, tail = divmod(2*suffix+a, low)
                code = (p ^ u, tail)
                nxt = (-fresh*(1 << (bits-1)),)+tuple(v//2 for v in w[:-1])
                require("B4", code == protected(step[s]) and nxt == transient(step[s]))
                require("B4", all(v % 2 == 0 for v in w[:-1]) and min(nxt) >= -(1 << (bits-1)))
    s = 1 << (n-1-8)
    require("B4", rows[9][s] == rows[9][0] and rows[8][s] != rows[8][0])
    require("B4", read[apply_word(t, s, [0]*8)] != read[apply_word(t, 0, [0]*8)])
    # Long stream, sequential versus chunked state with a rejected speculative branch.
    inputs = [((i*i+3*i+1)//5) % 4 for i in range(8192)]
    state = 0
    for end, j in enumerate(inputs, 1):
        state = t[j][state]
        if end in [128, 512, 2048, 8192]:
            require("B4", read[state] == ((sum(a//2 for a in inputs[:end]) % 2) ^ (inputs[end-n] % 2)))
    for width in [1, 7, 32, 63]:
        saved = 0
        for lo in range(0, len(inputs), width):
            branch = apply_word(t, saved, [2])
            require("B4", branch != saved)
            saved = apply_word(t, saved, inputs[lo:lo+width])
        require("B4", saved == state)
    note("B4", minimal_states=size, persistent_classes_by_horizon=curve,
         transition_cases=2*size*len(t), A8_bits=5, Q115_bits=1)


def orientation_channel():
    # States 0 and 1 are pending masks. 2 and 3 are settled answers.
    transition = ((0, 1, 2, 3), (2, 3, 2, 3), (3, 2, 2, 3))
    b = [F(1, 2), F(1, 2), 0, 1]
    require("B6", minimize(transition, b) == tuple(range(4)))
    require("B6", levels(transition, 4, 16)[-1] == tuple(range(4)))
    blind = [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]
    for letter in range(3):
        rows = [[1-b[transition[letter][s]], b[transition[letter][s]]] for s in range(2)]
        error = sub(rows, mm(blind, rows))
        require("B6", sum(map(norm2, error))*F(1, 2) == (0 if letter == 0 else F(1, 2)))
        require("B6", sub(rows, mm(eye(2), rows)) == scale(0, rows))
    atoms = list(product(range(2), repeat=2))
    for fault, mask in atoms:
        anchor = diag([(-1)**mask, 1])
        sign = int(det(anchor) < 0)
        require("B6", mm(adj(anchor), anchor) == eye(2) and sign == mask)
        require("B6", b[transition[1+(fault ^ mask)][sign]] == fault)
    require("B6", info(atoms, lambda r: r[0], lambda r: r[1], lambda r: r[0] ^ r[1]) == 16)


def exit_test():
    # Affine offset gives a contracting workspace. Read only after an exit.
    r = [[F(5, 13), F(-12, 13)], [F(12, 13), F(5, 13)]]
    require("X1", mm(adj(r), r) == eye(2))
    x = [1, 0]
    require("X1", mv(r, x) != x and mv(mm(r, r), x) != mv(r, x))
    require("X1", norm2(mv(scale(F(3, 10), r), x)) == F(9, 100))
    require("X1", F(1, 4) < F(11855, 39773) < F(1, 3))
    # A large turn alone cannot certify expansion. A strict contraction can turn.
    a = scale(F(1, 2), r)
    require("X1", mm(adj(a), a) == scale(F(1, 4), eye(2)))
    for k in range(1, 25):
        y = [1-F(1, 2**k), 0]
        require("X1", dist2(mv(r, x), mv(r, y)) == F(1, 4**k))
        require("X1", 1-y[0] == 2*((1+y[0])*F(1, 2)-y[0]))
    # Readout margin: a two-logit tie at equality and preservation above threshold.
    for margin in range(1, 6):
        require("X1", (margin-1 > 1) == (margin > 2))
        for a, b in product(range(-1, 2), repeat=2):
            require("X1", margin <= 2 or margin+a > b)
    # Symbolic input vs state-dependent gate: a nonlinear map need not be affine.
    f = lambda x: x*x
    require("X1", f(F(1, 2)) != (f(0)+f(1))*F(1, 2))


def main():
    for run in [check_wy, proj_checks, quantization, real_phase, strip, memory,
                table_laws, schur, board, machine, orientation_channel, exit_test]:
        run()
    print(json.dumps({"status": "PASS", "arithmetic": "Z,Q,Q[i]", "groups": len(counts),
                      "checks": sum(counts.values()), "predicates": dict(counts),
                      "witnesses": data}, indent=2, sort_keys=True, default=str, allow_nan=False))


if __name__ == "__main__":
    main()
