#!/usr/bin/env python3
"""INDEPENDENT audit of inventions/linkage (Hoeken straight-line linkage).

Exact int/Fraction arithmetic where the mathematics allows; explicit PASS/FAIL;
nonzero exit on any FAIL. No code imported from the repo.

Checks:
  B1. Exact Q(sqrt5) arithmetic (own Quad class): the 120-degree 'formula'
      design must satisfy g=(3+sqrt5)/2, r=(7+3sqrt5)/4 EXACTLY, and the
      certificate inequalities 1<g<=4, 2r>g+1 exactly.
  B2. dimensions.csv internal ratios (exact Fraction parse): OD/OA=g,
      AB/OA=DB/OA=BP/OA=r for both 120-degree designs.
  B3. First-principles four-bar kinematics (own solver, law of cosines,
      branch chosen by monotonic-x physical requirement):
      (a) rebuild link lengths from g,r alone by scaling stroke to 100 mm,
          compare to dimensions.csv;
      (b) replay all 2402 trajectory.csv rows (x_mm, y_mm);
      (c) recompute peak-to-valley height over the 120-degree stroke and
          compare to dimensions.csv height_range_um (headline 9.996->9.250 um);
      (d) verify stroke = 100 mm and the 'equalized alternate peaks/troughs'
          property of the formula design;
      (e) replay extrema.csv stationary angles/heights;
      (f) validate the solver against the classic Hoeken proportions
          (g=2, r=2.5) in controls.csv.
  B4. Exact Fraction recomputation of unseen.csv medians vs unseen_summary.csv
      (headline: median deviation 20.65 -> 10.54 um).
"""
import csv, sys
from fractions import Fraction as F
from pathlib import Path
from math import sin, cos, atan2, sqrt, pi, radians, degrees

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi513_cllc_rgbv/raw_t0/hla/inventions/linkage")
failures = []
def report(ok, msg):
    print(("PASS " if ok else "FAIL ") + msg)
    if not ok:
        failures.append(msg)

def frac(s):
    return F(s.strip())

# ---------------- B1: exact Q(sqrt5) ----------------
print("== B1: exact Q(sqrt5) verification of the 120-degree formula design ==")
class Quad:
    """a + b*sqrt(5) with a,b Fraction. Exact."""
    def __init__(self, a, b=F(0)):
        self.a, self.b = F(a), F(b)
    def __add__(self, o):
        o = o if isinstance(o, Quad) else Quad(o)
        return Quad(self.a + o.a, self.b + o.b)
    __radd__ = __add__
    def __sub__(self, o):
        return self + (-o if isinstance(o, Quad) else Quad(-o))
    def __neg__(self):
        return Quad(-self.a, -self.b)
    def __mul__(self, o):
        o = o if isinstance(o, Quad) else Quad(o)
        return Quad(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__
    def __eq__(self, o):
        o = o if isinstance(o, Quad) else Quad(o)
        return self.a == o.a and self.b == o.b
    def __lt__(self, o):
        o = o if isinstance(o, Quad) else Quad(o)
        d = self - o
        # sign of a+b*sqrt5 exactly
        if d.b == 0:
            return d.a < 0
        if d.a == 0:
            return d.b < 0
        if d.a * d.b > 0:
            return (d.a + d.b) < 0 if d.a > 0 else (d.a + d.b) < 0
        # opposite signs: compare a^2 vs 5b^2
        lhs = d.a * d.a
        rhs = 5 * d.b * d.b
        if d.a > 0:  # a>0, b<0: a+b*sqrt5 < 0 iff a^2 < 5b^2
            return lhs < rhs
        return lhs > rhs  # a<0, b>0: negative iff |a| > sqrt5*b iff a^2 > 5b^2
    def __le__(self, o):
        return self < o or self == o
    def sqrt(self):
        """Exact square root in Q(sqrt5) if it exists."""
        def isq(x):
            r = int(x ** 0.5)
            while r * r > x: r -= 1
            while (r + 1) ** 2 <= x: r += 1
            return r * r == x, r
        def qsqrt(fr):
            """exact rational square root of a nonneg Fraction, or None"""
            if fr < 0:
                return None
            ok1, r1 = isq(fr.numerator)
            ok2, r2 = isq(fr.denominator)
            return F(r1, r2) if (ok1 and ok2) else None
        if self.b == 0:
            r = qsqrt(self.a)
            if r is not None:
                return Quad(r, 0)
            r = qsqrt(self.a / 5)
            if r is not None:
                return Quad(0, r)
            return None
        # general: (x+y*s)^2 = a+b*s  =>  x^2 = (a +- sqrt(a^2-5b^2))/2
        disc = self.a * self.a - 5 * self.b * self.b
        s = qsqrt(disc)
        if s is None:
            return None
        for sign in (1, -1):
            x = qsqrt((self.a + sign * s) / 2)
            if x is None or x == 0:
                continue
            y = self.b / (2 * x)
            cand = Quad(x, y)
            if cand * cand == self:
                return cand
        return None
    def to_float(self):
        return float(self.a) + float(self.b) * sqrt(5.0)

SQ5 = Quad(0, 1)
g_exact = Quad(F(3, 2), F(1, 2))          # (3+sqrt5)/2
r_exact = Quad(F(7, 4), F(3, 4))          # (7+3sqrt5)/4

# design(beta=120): c=cos(60)=1/2; g=(4+c+sqrt((4+c)^2-9))/3; r=(3g-1)/2
c = F(1, 2)
lhs = Quad(3) * g_exact - Quad(4 + c)     # 3g-(4+c)
rhs2 = Quad((4 + c) ** 2 - 9)             # (4+c)^2-9
root = rhs2.sqrt()
report(root is not None and lhs == root, "exact: 3g-(4+c) == sqrt((4+c)^2-9) in Q(sqrt5) for g=(3+sqrt5)/2, c=1/2")
report(Quad(2) * r_exact == Quad(3) * g_exact - Quad(1), "exact: r == (3g-1)/2 in Q(sqrt5)")
report(Quad(1) < g_exact and g_exact <= Quad(4), "exact certificate: 1 < g <= 4")
report(Quad(2) * r_exact > g_exact + Quad(1), "exact certificate: 2r > g+1")
print(f"INFO g = {g_exact.to_float():.15f}, r = {r_exact.to_float():.15f}")

# compare with dimensions.csv (work_deg=120, design=formula)
dim = list(csv.DictReader((BASE / "dimensions.csv").open(encoding="utf-8-sig")))
row_f = next(r for r in dim if r["work_deg"] == "120" and r["design"] == "formula")
row_n = next(r for r in dim if r["work_deg"] == "120" and r["design"] == "Norton")
gf, rf = frac(row_f["g"]), frac(row_f["r"])
g_exact_f = F(repr(g_exact.to_float()))
r_exact_f = F(repr(r_exact.to_float()))
report(abs(gf - g_exact_f) / gf < F(1, 10 ** 14),
       f"dimensions.csv g={float(gf):.15f} matches exact (3+sqrt5)/2 to <1e-14 relative")
report(abs(rf - r_exact_f) / rf < F(1, 10 ** 14),
       f"dimensions.csv r={float(rf):.15f} matches exact (7+3sqrt5)/4 to <1e-14 relative")

# ---------------- B2: ratio checks ----------------
print("== B2: dimensions.csv link ratios (exact Fraction) ==")
for row, name in ((row_n, "Norton"), (row_f, "formula")):
    OD, OA = frac(row["OD_mm"]), frac(row["OA_mm"])
    AB, DB, BP = frac(row["AB_mm"]), frac(row["DB_mm"]), frac(row["BP_mm"])
    g_csv, r_csv = frac(row["g"]), frac(row["r"])
    report(abs(OD / OA - g_csv) / g_csv < F(1, 10 ** 12), f"{name}: OD/OA == g (rel err {float(abs(OD/OA-g_csv)/g_csv):.2e})")
    for lbl, L in (("AB", AB), ("DB", DB), ("BP", BP)):
        report(abs(L / OA - r_csv) / r_csv < F(1, 10 ** 12), f"{name}: {lbl}/OA == r (rel err {float(abs(L/OA-r_csv)/r_csv):.2e})")
    report(AB == DB and DB == BP, f"{name}: AB == DB == BP exactly (Fraction)")

# ---------------- B3: first-principles kinematics ----------------
print("== B3: first-principles four-bar solver ==")
def solve_p(phi_rad, OD, OA, AB, DB, BP, branch):
    """Coupler point P of the four-bar O-A-B-D with coupler extension to P.
    O=(0,0) crank pivot, A = OA*(cos phi, sin phi), D=(OD,0).
    B from law of cosines; P = A + (AB+BP)/AB * (B-A). Own implementation."""
    Ax, Ay = OA * cos(phi_rad), OA * sin(phi_rad)
    Dx, Dy = OD, 0.0
    dx, dy = Dx - Ax, Dy - Ay
    d = sqrt(dx * dx + dy * dy)
    if d > AB + DB or d < abs(AB - DB) or d == 0:
        raise ValueError("no assembly")
    cos_alpha = (AB * AB + d * d - DB * DB) / (2 * AB * d)
    cos_alpha = max(-1.0, min(1.0, cos_alpha))
    alpha = __import__("math").acos(cos_alpha)
    base = atan2(dy, dx)
    best = None
    for sgn in (1, -1):
        th = base + sgn * alpha * branch
        Bx, By = Ax + AB * cos(th), Ay + AB * sin(th)
        k = (AB + BP) / AB
        Px, Py = Ax + k * (Bx - Ax), Ay + k * (By - Ay)
        if best is None:
            best = (Px, Py)
        # choose branch giving larger y at mid-stroke (physical: pen above frame)
        if phi_rad == pi and Py > best[1]:
            best = (Px, Py)
    return best

def trajectory(OD, OA, AB, DB, BP, n=2001, lo=120.0, hi=240.0):
    pts = []
    for i in range(n):
        phi = radians(lo + (hi - lo) * i / (n - 1))
        pts.append((phi,) + solve_p(phi, OD, OA, AB, DB, BP, 1))
    return pts

def parts_from_gr(g, r):
    """Scale crank so the 120-degree stroke is exactly 100 mm (first principles)."""
    unit = trajectory(g, 1.0, r, r, r, n=4001)
    xs = [p[1] for p in unit]
    stroke_unit = xs[0] - xs[-1]
    k = 100.0 / stroke_unit
    return g * k, k, r * k, r * k, r * k, stroke_unit

for row, name, gval, rval in ((row_n, "Norton", float(frac(row_n["g"])), float(frac(row_n["r"]))),
                              (row_f, "formula", g_exact.to_float(), r_exact.to_float())):
    ODm, OAm, ABm, DBm, BPm, stroke_unit = parts_from_gr(gval, rval)
    ok = all(abs(a - float(frac(b))) / abs(float(frac(b))) < 1e-9 for a, b in
             ((ODm, row["OD_mm"]), (OAm, row["OA_mm"]), (ABm, row["AB_mm"]),
              (DBm, row["DB_mm"]), (BPm, row["BP_mm"])))
    report(ok, f"{name}: link lengths rebuilt from (g,r) by 100mm-stroke scaling match dimensions.csv (<1e-9 rel)")

    # (b) replay trajectory.csv
    traj = [r for r in csv.DictReader((BASE / "trajectory.csv").open(encoding="utf-8-sig")) if r["design"] == name]
    OD, OA = float(frac(row["OD_mm"])), float(frac(row["OA_mm"]))
    AB, DB, BP = float(frac(row["AB_mm"])), float(frac(row["DB_mm"])), float(frac(row["BP_mm"]))
    maxdx = maxdy = 0.0
    mono = True
    prevx = None
    for t in traj:
        phi = radians(float(frac(t["angle_deg"])))
        px, py = solve_p(phi, OD, OA, AB, DB, BP, 1)
        maxdx = max(maxdx, abs(px - float(frac(t["x_mm"]))))
        maxdy = max(maxdy, abs(py - float(frac(t["y_mm"]))))
        if prevx is not None and px >= prevx:
            mono = False
        prevx = px
    report(len(traj) == 1201, f"{name}: trajectory.csv has 1201 rows (found {len(traj)})")
    report(maxdx < 1e-6 and maxdy < 1e-6,
           f"{name}: trajectory replay max |dx|={maxdx:.2e} mm, |dy|={maxdy:.2e} mm (<1e-6)")
    report(mono, f"{name}: x strictly decreasing over stroke (physical branch confirmed)")

    # (c) peak-to-valley over the stroke, dense + golden refine
    def y_at(phi_deg):
        return solve_p(radians(phi_deg), OD, OA, AB, DB, BP, 1)[1]
    N = 200001
    ys = [y_at(120.0 + 120.0 * i / (N - 1)) for i in range(N)]
    imax = max(range(N), key=lambda i: ys[i])
    imin = min(range(N), key=lambda i: ys[i])
    def refine(idx, want_max):
        lo = 120.0 + 120.0 * max(idx - 1, 0) / (N - 1)
        hi = 120.0 + 120.0 * min(idx + 1, N - 1) / (N - 1)
        gr = (sqrt(5) - 1) / 2
        a, b = lo, hi
        c1, d1 = b - gr * (b - a), a + gr * (b - a)
        for _ in range(200):
            if (y_at(c1) > y_at(d1)) == want_max:
                b = d1
            else:
                a = c1
            c1, d1 = b - gr * (b - a), a + gr * (b - a)
        return (a + b) / 2
    phi_max, phi_min = refine(imax, True), refine(imin, False)
    ptp_um = (y_at(phi_max) - y_at(phi_min)) * 1000.0
    want_um = float(frac(row["height_range_um"]))
    report(abs(ptp_um - want_um) < 1e-6,
           f"{name}: peak-to-valley = {ptp_um:.9f} um vs dimensions.csv {want_um:.9f} um (dev {abs(ptp_um-want_um):.2e})")

    # (d) stroke exactly 100 mm and equalization (formula design)
    x_lo = solve_p(radians(120.0), OD, OA, AB, DB, BP, 1)[0]
    x_hi = solve_p(radians(240.0), OD, OA, AB, DB, BP, 1)[0]
    report(abs((x_lo - x_hi) - 100.0) < 1e-9, f"{name}: stroke = {x_lo-x_hi:.12f} mm (==100 within 1e-9)")
    if name == "formula":
        y_mid = y_at(180.0)
        y_end = y_at(240.0)
        y_peak = y_at(phi_max)
        y_trough = y_at(phi_min)
        report(abs((y_end - y_mid) - (y_peak - y_mid)) < 1e-9,
               f"formula: alternate peaks equalized: y(240°)-y(180°)={1e3*(y_end-y_mid):.9f} um == "
               f"y(peak)-y(180°)={1e3*(y_peak-y_mid):.9f} um")
        report(abs(y_trough - y_mid) < 1e-9,
               f"formula: alternate troughs equalized: y(trough)-y(180°) = {1e3*(y_trough-y_mid):.2e} um == 0")

    # (e) extrema.csv replay. extrema.csv lists the HALF interval [mid, end]
    # (angle_from_mid in [0,60]); we first verify the coupler height is symmetric
    # about mid-stroke, which makes the half-interval listing complete.
    sym = 0.0
    for i in range(1, 2000):
        dl = 60.0 * i / 2000
        sym = max(sym, abs(y_at(180.0 - dl) - y_at(180.0 + dl)))
    report(sym < 1e-9, f"{name}: coupler height symmetric about mid-stroke (max dev {sym:.2e} mm) "
                       "-> half-interval extrema listing is complete")
    ext = [r for r in csv.DictReader((BASE / "extrema.csv").open(encoding="utf-8-sig"))
           if r["work_deg"] == "120" and r["design"] == name]
    M = 20001
    ph = [180.0 + 60.0 * i / (M - 1) for i in range(M)]   # half interval [mid, end]
    yv = [y_at(p) for p in ph]
    gr = (sqrt(5) - 1) / 2
    def golden(lo, hi, want_max):
        a, b = lo, hi
        c1, d1 = b - gr * (b - a), a + gr * (b - a)
        for _ in range(200):
            if (y_at(c1) > y_at(d1)) == want_max:
                b = d1
            else:
                a = c1
            c1, d1 = b - gr * (b - a), a + gr * (b - a)
        return (a + b) / 2
    found = []
    for i in range(1, M - 1):
        if (yv[i] >= yv[i - 1] and yv[i] >= yv[i + 1]) or (yv[i] <= yv[i - 1] and yv[i] <= yv[i + 1]):
            if yv[i] != yv[i - 1] or yv[i] != yv[i + 1]:
                want_max = yv[i] >= yv[i - 1] and yv[i] >= yv[i + 1]
                found.append(golden(ph[i - 1], ph[i + 1], want_max))
    found = sorted(set([round(f, 9) for f in found] + [180.0, 240.0]))
    csv_angles = sorted(float(frac(r["angle_from_mid_deg"])) + 180.0 for r in ext)
    match = len(found) == len(csv_angles) and all(abs(a - b) < 1e-3 for a, b in zip(found, csv_angles))
    report(match, f"{name}: half-interval extrema angles {[round(f,4) for f in found]} vs csv "
                  f"{[round(a,4) for a in csv_angles]} (tol 1e-3 deg)")
    y_mid = y_at(180.0)
    okvals = True
    for r in ext:
        ang = 180.0 + float(frac(r["angle_from_mid_deg"]))
        dev = abs((y_at(ang) - y_mid) * 1000.0 - float(frac(r["y_minus_mid_um"])))
        if dev > 1e-6:
            okvals = False
    report(okvals, f"{name}: extrema.csv y-offsets reproduced within 1e-6 um")

# (f) classic Hoeken validation of my solver
print("== B3f: solver validation against classic Hoeken proportions (controls.csv) ==")
ctrl = list(csv.DictReader((BASE / "controls.csv").open(encoding="utf-8-sig")))
classic = next(r for r in ctrl if r["source"] == "classic")
g_c, r_c = float(frac(classic["g"])), float(frac(classic["r"]))
ODc, OAc, ABc, DBc, BPc, _ = parts_from_gr(g_c, r_c)
report(abs(OAc - float(frac(classic["crank_mm"]))) / OAc < 1e-9,
       f"classic: crank {OAc:.6f} mm vs controls.csv {float(frac(classic['crank_mm'])):.6f} mm")
xc0 = solve_p(radians(120.0), ODc, OAc, ABc, DBc, BPc, 1)[0]
xc1 = solve_p(radians(240.0), ODc, OAc, ABc, DBc, BPc, 1)[0]
report(abs((xc0 - xc1) - 100.0) < 1e-9, f"classic: stroke = {xc0-xc1:.9f} mm")
Nc = 200001
ysc = [solve_p(radians(120.0 + 120.0 * i / (Nc - 1)), ODc, OAc, ABc, DBc, BPc, 1)[1] for i in range(Nc)]
ptp_c = (max(ysc) - min(ysc)) * 1000.0
want_c = float(frac(classic["height_range_um"]))
report(abs(ptp_c - want_c) < 1e-3,
       f"classic Hoeken (g=2,r=2.5): peak-to-valley {ptp_c:.6f} um vs controls.csv {want_c:.6f} um")

# ---------------- B4: exact medians of unseen.csv ----------------
print("== B4: exact Fraction medians of unseen.csv vs unseen_summary.csv ==")
un = list(csv.DictReader((BASE / "unseen.csv").open(encoding="utf-8-sig")))
summ = list(csv.DictReader((BASE / "unseen_summary.csv").open(encoding="utf-8-sig")))
groups = {}
for r in un:
    groups.setdefault((r["design"], r["adjust"]), []).append(frac(r["height_range_um"]))
for s in summ:
    key = (s["design"], s["adjust"])
    vals = sorted(groups[key])
    n = len(vals)
    med = vals[n // 2] if n % 2 == 1 else (vals[n // 2 - 1] + vals[n // 2]) / 2
    want = frac(s["median_um"])
    report(abs(med - want) / want < F(1, 10 ** 9),
           f"{key}: exact median {float(med):.9f} um vs summary {float(want):.9f} um (n={n})")
# headline: formula fixed -> travel median reduction
med = {}
for s in summ:
    key = (s["design"], s["adjust"])
    vals = sorted(groups[key]); n = len(vals)
    med[key] = vals[n // 2] if n % 2 == 1 else (vals[n // 2 - 1] + vals[n // 2]) / 2
red = (med[("formula", "fixed")] - med[("formula", "travel")])
report(abs(float(med[("formula", "fixed")]) - 20.65) < 0.01 and abs(float(med[("formula", "travel")]) - 10.54) < 0.01,
       f"headline medians: formula fixed {float(med[('formula','fixed')]):.4f} um, travel {float(med[('formula','travel')]):.4f} um (claim 20.65 -> 10.54)")

print()
if failures:
    print(f"RESULT: {len(failures)} FAILURES")
    sys.exit(1)
print("RESULT: ALL CHECKS PASSED")
sys.exit(0)
