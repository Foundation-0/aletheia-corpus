import math
from fractions import Fraction
import numpy as np
from scipy.optimize import root, brentq

# Rational triangle a1=(1,0), a2=(-1/2, 13/15), a3=(-1/2, -13/15), a4=(0,0)
X4 = np.array([[1.0, 0.0], [-0.5, 13.0/15.0], [-0.5, -13.0/15.0], [0.0, 0.0]])
def gH(p, X, q):
    diff = p[None, :] - X
    r2 = np.sum(diff**2, axis=1)
    g = np.sum((-2.0 * q / r2**2)[:, None] * diff, axis=0)
    H = np.zeros((2, 2))
    for i in range(len(q)):
        H += (8.0 * q[i] / r2[i]**3) * np.outer(diff[i], diff[i]) - (2.0 * q[i] / r2[i]**2) * np.eye(2)
    return g, H

# Solve exact equilibrium & isotropy at (-t, 0):
def q4_of_t(t):
    # force along x at (-t, 0) from X4:
    # a1=(1,0): (-t-1)/(1+t)^4 = -1/(1+t)^3
    # a2,a3=(-1/2, +-13/15): 2*(0.5 - t) / ((0.5 - t)^2 + (13/15)^2)^2
    # a4=(0,0): -q4 / t^3
    r2_23 = (0.5 - t)**2 + (13.0/15.0)**2
    return (t**3) * (2.0*(0.5 - t)/(r2_23**2) - 1.0/(1.0 + t)**3)

def hdiff(t):
    q4 = q4_of_t(t)
    _, H = gH(np.array([-t, 0.0]), X4, np.array([1.0, 1.0, 1.0, q4]))
    return H[0, 0] - H[1, 1]

t_iso = brentq(hdiff, 0.05, 0.30)
q4_iso = q4_of_t(t_iso)
print(f"Rational triangle exact t_iso = {t_iso:.10f}, q4_iso = {q4_iso:.10e}")
# Pick clean rational approximations!
t_rat = Fraction(t_iso).limit_denominator(100000)
q4_rat = Fraction(q4_iso).limit_denominator(10000000)
p5 = np.array([-float(t_rat), 0.0])
q5_rat = Fraction(1, 10**6)
X5 = np.vstack([X4, p5[None, :]])
q5_arr = np.array([1.0, 1.0, 1.0, float(q4_rat), float(q5_rat)])
print(f"Chosen clean rationals: t_rat={t_rat} ({float(t_rat):.8f}), q4_rat={q4_rat} ({float(q4_rat):.8e}), q5_rat={q5_rat}")
_, H4 = gH(p5, X4, np.array([1.0, 1.0, 1.0, float(q4_rat)]))
print(f"  At p5 before q5: H4 eigs = {np.linalg.eigvalsh(H4)}, g4 = {gH(p5, X4, np.array([1.0, 1.0, 1.0, float(q4_rat)]))[0]}")

# Find all 5 strict minima!
R_est = (2 * float(q5_rat) / H4[0, 0])**0.25
seeds = [p5 + R_est * np.array([math.cos(a), math.sin(a)]) for a in np.linspace(0, 2*math.pi, 36, endpoint=False)]
seeds += [np.array([0.0871, 0.1518]), np.array([0.0871, -0.1518])]
mins = []
for s in seeds:
    sol = root(lambda p: gH(p, X5, q5_arr)[0], s, tol=1e-14)
    if sol.success:
        g, H = gH(sol.x, X5, q5_arr)
        eigs = np.linalg.eigvalsh(H)
        if np.linalg.norm(g) < 1e-11 and eigs[0] > 1e-4:
            if all(np.linalg.norm(sol.x - m) > 1e-4 for m in mins):
                mins.append(sol.x)
print(f"FOUND {len(mins)} STRICT PLANAR MINIMA FOR PURE-Q N=5 (alpha=1):")
for i, m in enumerate(mins):
    _, H = gH(m, X5, q5_arr)
    print(f"  #{i+1}: p=({m[0]:.10f}, {m[1]:.10f}), eigs={np.round(np.linalg.eigvalsh(H), 6)}")

# Test EXACT RATIONAL INTERVAL KRAWCZYK CERTIFICATION of all 5 minima!
class IV:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
    def __add__(self, o):
        if not isinstance(o, IV): o = IV(o)
        return IV(self.lo + o.lo, self.hi + o.hi)
    def __neg__(self):
        return IV(-self.hi, -self.lo)
    def __sub__(self, o):
        if not isinstance(o, IV): o = IV(o)
        return IV(self.lo - o.hi, self.hi - o.lo)
    def __mul__(self, o):
        if not isinstance(o, IV): o = IV(o)
        ps = (self.lo*o.lo, self.lo*o.hi, self.hi*o.lo, self.hi*o.hi)
        return IV(min(ps), max(ps))
    def __truediv__(self, o):
        if not isinstance(o, IV): o = IV(o)
        if o.lo <= 0 <= o.hi: raise ZeroDivisionError("Interval contains 0")
        return self * IV(Fraction(1, 1)/o.hi, Fraction(1, 1)/o.lo)
    def sq(self):
        if self.lo <= 0 <= self.hi:
            return IV(Fraction(0), max(self.lo*self.lo, self.hi*self.hi))
        a, b = self.lo*self.lo, self.hi*self.hi
        return IV(min(a, b), max(a, b))

X5_Q = [(Fraction(1), Fraction(0)), (Fraction(-1, 2), Fraction(13, 15)), (Fraction(-1, 2), Fraction(-13, 15)), (Fraction(0), Fraction(0)), (-t_rat, Fraction(0))]
q5_Q = [Fraction(1), Fraction(1), Fraction(1), q4_rat, q5_rat]

def g_Q(px, py):
    gx, gy = Fraction(0), Fraction(0)
    for (ax, ay), qi in zip(X5_Q, q5_Q):
        dx, dy = px - ax, py - ay
        r2 = dx*dx + dy*dy
        f = Fraction(-2) * qi / (r2 * r2)
        gx += f * dx
        gy += f * dy
    return gx, gy

def H_IV(bx, by):
    h00, h01, h11 = IV(Fraction(0)), IV(Fraction(0)), IV(Fraction(0))
    for (ax, ay), qi in zip(X5_Q, q5_Q):
        dx, dy = bx - ax, by - ay
        r2 = dx.sq() + dy.sq()
        r4 = r2 * r2
        r6 = r4 * r2
        c8 = IV(Fraction(8) * qi) / r6
        c2 = IV(Fraction(2) * qi) / r4
        h00 = h00 + c8 * dx.sq() - c2
        h01 = h01 + c8 * dx * dy
        h11 = h11 + c8 * dy.sq() - c2
    return h00, h01, h11

rad = Fraction(1, 10**6)
all_ok = True
boxes = []
for i, m in enumerate(mins):
    px = Fraction(round(m[0] * 10**9), 10**9)
    py = Fraction(round(m[1] * 10**9), 10**9)
    bx, by = IV(px - rad, px + rad), IV(py - rad, py + rad)
    gx, gy = g_Q(px, py)
    # Approximate inverse Y at center using exact H at center:
    h00c, h01c, h11c = H_IV(IV(px), IV(py))
    detc = h00c.lo * h11c.lo - h01c.lo * h01c.lo
    y00, y01, y10, y11 = h11c.lo/detc, -h01c.lo/detc, -h01c.lo/detc, h00c.lo/detc
    # Interval Hessian on box:
    h00, h01, h11 = H_IV(bx, by)
    # Check H > 0 throughout box: trace.lo > 0 and det.lo > 0!
    tr_iv = h00 + h11
    det_iv = h00 * h11 - h01.sq()
    # Krawczyk operator K(B) - p0 = -Y g(p0) + (I - Y H(B)) * [-rad, rad]^2
    nx = -(y00 * gx + y01 * gy)
    ny = -(y10 * gx + y11 * gy)
    m00 = IV(Fraction(1)) - (IV(y00)*h00 + IV(y01)*h01)
    m01 = -(IV(y00)*h01 + IV(y01)*h11)
    m10 = -(IV(y10)*h00 + IV(y11)*h01)
    m11 = IV(Fraction(1)) - (IV(y10)*h01 + IV(y11)*h11)
    dz = IV(-rad, rad)
    kx = IV(nx) + m00 * dz + m01 * dz
    ky = IV(ny) + m10 * dz + m11 * dz
    inside = (kx.lo > -rad and kx.hi < rad and ky.lo > -rad and ky.hi < rad)
    posdef = (tr_iv.lo > 0 and det_iv.lo > 0)
    print(f"  EXACT-Q KRAWCZYK min #{i+1}: K(B) subset int(B)? {inside}; H>0 on B? {posdef} (tr_lo={float(tr_iv.lo):.4f}, det_lo={float(det_iv.lo):.4f})")
    all_ok = all_ok and inside and posdef
    boxes.append((bx, by))

# Verify pairwise disjointness of all 5 certified boxes!
disj = True
for i in range(len(boxes)):
    for j in range(i+1, len(boxes)):
        bix, biy = boxes[i]
        bjx, bjy = boxes[j]
        sep = (bix.hi < bjx.lo or bjx.hi < bix.lo or biy.hi < bjy.lo or bjy.hi < biy.lo)
        disj = disj and sep
print(f"ALL 5 STRICT PLANAR MINIMA CERTIFIED IN PURE EXACT Q (ZERO FLOATS)? {all_ok and disj and len(boxes) == 5}")
