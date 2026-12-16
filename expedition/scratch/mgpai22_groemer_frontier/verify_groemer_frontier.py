"""Exact Z/Q algebraic tomography of the groemer-disks 121-point frontier.

Zero floats, zero bare asserts. All real quantities live in Q(sqrt(3)),
represented as pairs (a, b) of fractions.Fraction meaning a + b*sqrt(3).
Signs are decided by exact integer square comparison, never by evaluation.

Modes:
  (default)   run all checks, self-run 3x -I parity, write GROEMER_FRONTIER_CERT.json
  --single    run all checks, print deterministic summary JSON (no file write)
"""
import hashlib
import json
import math
import os
import subprocess
import sys
from fractions import Fraction

PORTAL = os.path.expanduser(
    "~/.cache/aletheia-work/mgpai22_math_portal/"
    "math-sprint/results/groemer-disks")
CERT_NAME = "GROEMER_FRONTIER_CERT.json"


class VerificationError(Exception):
    pass


class Runner:
    def __init__(self):
        self.checks = 0
        self.failures = 0
        self.groups = {}

    def check(self, group, name, cond):
        self.checks += 1
        self.groups.setdefault(group, 0)
        self.groups[group] += 1
        if not cond:
            self.failures += 1
            raise VerificationError(group + "/" + name)


# ---- Q(sqrt(3)) arithmetic: (a, b) = a + b*sqrt(3), a,b Fraction ----
def q(a, b=0):
    return (Fraction(a), Fraction(b))


def qadd(u, v):
    return (u[0] + v[0], u[1] + v[1])


def qsub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def qmul(u, v):
    return (u[0] * v[0] + 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def qconj(u):
    return (u[0], -u[1])


def qdiv(u, v):
    d = v[0] * v[0] - 3 * v[1] * v[1]
    if d == 0:
        raise VerificationError("division by zero norm in Q(sqrt3)")
    n = qmul(u, qconj(v))
    return (n[0] / d, n[1] / d)


def qsign(u):
    """Exact sign of a + b*sqrt(3) via integer comparison a^2 vs 3 b^2."""
    a, b = u
    if a == 0 and b == 0:
        return 0
    if b == 0:
        return 1 if a > 0 else -1
    if a == 0:
        return 1 if b > 0 else -1
    if a > 0 and b > 0:
        return 1
    if a < 0 and b < 0:
        return -1
    # opposite signs: compare a^2 and 3 b^2 over a common integer denominator
    da, db = a.denominator, b.denominator
    lhs = (a.numerator * db) ** 2
    rhs = 3 * (b.numerator * da) ** 2
    if lhs == rhs:
        raise VerificationError("sqrt(3) rationality contradiction")
    if lhs > rhs:
        return 1 if a > 0 else -1
    return 1 if b > 0 else -1


def qstr(u):
    def f(x):
        return str(x.numerator) if x.denominator == 1 else str(x)
    return f(u[0]) + " + (" + f(u[1]) + ")*sqrt(3)"


def qint(u):
    if u[1] != 0:
        raise VerificationError("expected rational integer element")
    if u[0].denominator != 1:
        raise VerificationError("expected integer")
    return u[0].numerator


# ---- lattice / hull helpers (integer axial coordinates) ----
def frame_lattice(p, qq, l, h):
    return [(i, j) for i in range(p + 1) for j in range(qq + 1)
            if i + j >= l and i + j + h <= p + qq]


def cuts_centers(s, x, y, z):
    return [(i, j) for i in range(s - y + 1)
            for j in range(max(0, x - i), min(s - i, s - z) + 1)]


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def hull(pts):
    pts = sorted(set(pts))
    if len(pts) <= 1:
        return pts
    lower = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def rotate_to(poly, first):
    i = poly.index(first)
    return poly[i:] + poly[:i]


def twice_area_axial(poly):
    t = 0
    for k in range(len(poly)):
        a, b = poly[k], poly[(k + 1) % len(poly)]
        t += a[0] * b[1] - b[0] * a[1]
    return t


def edge_norm2(d):
    di, dj = d
    return di * di + di * dj + dj * dj


def perimeter_q(poly):
    """Cartesian perimeter as Q(sqrt3); embedding det is 2*sqrt(3)."""
    total = q(0)
    for k in range(len(poly)):
        a, b = poly[k], poly[(k + 1) % len(poly)]
        v = edge_norm2((b[0] - a[0], b[1] - a[1]))
        r = math.isqrt(v)
        if r * r == v:
            total = qadd(total, q(2 * r))
        else:
            s = math.isqrt(v // 3)
            if v % 3 == 0 and s * s * 3 == v:
                total = qadd(total, q(0, 2 * s))
            else:
                raise VerificationError("edge length outside Q(sqrt3)")
    return total


def form(x, y, z):
    return x * x + 3 * y * y + 3 * z * z


def representable(target, bound_x, bound_yz):
    for x in range(-bound_x, bound_x + 1):
        rx = target - x * x
        if rx < 0:
            continue
        for y in range(-bound_yz, bound_yz + 1):
            ry = rx - 3 * y * y
            if ry < 0:
                continue
            if ry % 3:
                continue
            z2 = ry // 3
            z = math.isqrt(z2)
            if z * z == z2:
                return (x, y, z)
    return None


def strip9(d):
    u = d
    j = 0
    while u and u % 9 == 0:
        u //= 9
        j += 1
    return u, j


def main_checks(R):
    findings = {}

    # ---- A. frame arithmetic and point sets ----
    R.check("A", "first_count_identity", 2 * 121 + 10 * 11 + 3 * 4 == 2 * 13 * 14)
    R.check("A", "full_count_identity", 2 * 122 + 9 * 10 + 5 * 6 == 2 * 13 * 14)
    first = frame_lattice(12, 13, 10, 3)
    full = frame_lattice(12, 13, 9, 5)
    R.check("A", "first_card", len(first) == 121)
    R.check("A", "full_card", len(full) == 122)
    R.check("A", "erase_corner_member", (0, 9) in full)
    corner = [p for p in full if p != (0, 9)]
    R.check("A", "corner_card", len(corner) == 121)
    R.check("A", "steps_first", 2 * (12 + 13) - (10 + 3) == 37)
    R.check("A", "steps_full", 2 * (12 + 13) - (9 + 5) == 36)

    cuts37 = cuts_centers(22, 10, 10, 9)
    R.check("A", "cuts37_match_frame", set(cuts37) == set(first))
    with open(PORTAL + "/centers121.json", encoding="utf-8") as fh:
        fx = json.load(fh)
    R.check("A", "fixture_steps", fx["steps"] == 37 and fx["L"] == 36
            and fx["D"] == 72 and fx["exceptional"] is True)
    R.check("A", "fixture_centers_match",
            set(map(tuple, fx["axial_centers"])) == set(first))

    for name, pts in (("first", first), ("corner", corner)):
        ok = True
        s = set(pts)
        for a in pts:
            for b in pts:
                if a != b:
                    di, dj = a[0] - b[0], a[1] - b[1]
                    if di * di + di * dj + dj * dj < 1:
                        ok = False
        R.check("A", name + "_separated", ok and len(s) == len(pts))

    hf = hull(first)
    hc = hull(corner)
    exp_f = [(0, 10), (10, 0), (12, 0), (12, 10), (9, 13), (0, 13)]
    exp_c = [(0, 10), (1, 8), (9, 0), (12, 0), (12, 8), (7, 13), (0, 13)]
    R.check("A", "first_hull", rotate_to(hf, (0, 10)) == exp_f)
    R.check("A", "corner_hull", rotate_to(hc, (0, 10)) == exp_c)

    for name, pts, poly in (("first", first, hf), ("corner", corner, hc)):
        inside = all(cross(poly[k], poly[(k + 1) % len(poly)], p) >= 0
                     for p in pts for k in range(len(poly)))
        R.check("A", name + "_hull_contains", inside)

    # corner half-plane certificate: 2i+j >= 10 removes exactly (0,9)
    viol = [p for p in full if 2 * p[0] + p[1] < 10]
    R.check("A", "corner_halfplane_unique", viol == [(0, 9)])
    R.check("A", "corner_region_bounds",
            all(0 <= i <= 12 and 0 <= j <= 13 and 9 <= i + j <= 20
                and 2 * i + j >= 10 for (i, j) in corner))

    # ---- B. exact Q(sqrt3) invariants ----
    R.check("B", "first_twice_area", twice_area_axial(exp_f) == 203)
    R.check("B", "corner_twice_area", twice_area_axial(exp_c) == 205)
    area_f = q(0, 203)   # shoelace/2 in Cartesian = sqrt3 * T_axial
    area_c = q(0, 205)
    per_f = perimeter_q(exp_f)
    per_c = perimeter_q(exp_c)
    R.check("B", "first_perimeter", per_f == q(74))
    R.check("B", "corner_perimeter", per_c == q(68, 2))

    # candidate(n,p) = 2*sqrt3*(n-1) + (2-sqrt3)*p  (A+P, pi cancels)
    def candidate(n, p):
        return qadd(q(0, 2 * (n - 1)), qmul(q(2, -1), q(p)))
    R.check("B", "first_value", qadd(area_f, per_f) == candidate(121, 37)
            == q(74, 203))

    dA = qsub(area_c, area_f)
    dP = qsub(per_c, per_f)
    R.check("B", "delta_area", dA == q(0, 2))
    R.check("B", "delta_perimeter", dP == q(-6, 2))
    Rcrit = q(Fraction(1, 2), Fraction(1, 2))
    R.check("B", "slope_negative", qsign(dP) < 0)
    R.check("B", "root_identity", qadd(dA, qmul(Rcrit, dP)) == q(0))
    R.check("B", "root_from_division", qdiv(qsub(q(0), dA), dP) == Rcrit)
    R.check("B", "R_minpoly",
            qsub(qsub(qmul(q(2), qmul(Rcrit, Rcrit)), qmul(q(2), Rcrit)),
                 q(1)) == q(0))

    # gap law Delta(rho) = dA + rho*dP = (rho-R)*dP on a Q(sqrt3) grid
    grid_ok = True
    for a in range(-2, 5):
        for b in range(-2, 3):
            for den in (1, 2, 3, 6):
                rho = q(Fraction(a, den), Fraction(b, den))
                lhs = qadd(dA, qmul(rho, dP))
                rhs = qmul(qsub(rho, Rcrit), dP)
                if lhs != rhs:
                    grid_ok = False
    R.check("B", "gap_affine_law_grid", grid_ok)

    # irrationality of R: rational root theorem on 2x^2-2x-1, p|1, q|2
    irr = True
    for p in (-1, 1):
        for qq in (1, 2):
            for sgn in (-1, 1):
                x = Fraction(sgn * p, qq)
                if 2 * x * x - 2 * x - 1 == 0:
                    irr = False
    R.check("B", "R_irrational_ratroot", irr)
    R.check("B", "disc12_nonsquare", math.isqrt(12) ** 2 != 12)

    # sign verdicts at / near the tie radius
    def gap(rho):
        return qadd(dA, qmul(rho, dP))
    verdicts = {}
    probes = {
        "rho=1 (unit disks)": (q(1), 1),
        "rho=R (tie)": (Rcrit, 0),
        "rho=R-1/10^6": (qsub(Rcrit, q(Fraction(1, 10**6))), 1),
        "rho=R+1/10^6": (qadd(Rcrit, q(Fraction(1, 10**6))), -1),
        "rho=6/5": (q(Fraction(6, 5)), 1),
        "rho=(16-5sqrt3)/6": (q(Fraction(16, 6), Fraction(-5, 6)), 1),
        "rho=137/100": (q(Fraction(137, 100)), -1),
        "rho=3/2": (q(Fraction(3, 2)), -1),
        "rho=(8-3sqrt3)/2": (q(4, Fraction(-3, 2)), -1),
        "rho=sqrt3/2": (q(0, Fraction(1, 2)), 1),
    }
    for label, (rho, want) in probes.items():
        s = qsign(gap(rho))
        verdicts[label] = {"rho": qstr(rho), "gap": qstr(gap(rho)),
                           "sign": s, "corner_vs_frame":
                           "loses" if s > 0 else ("ties" if s == 0 else "wins")}
        R.check("B", "sign[" + label + "]", s == want)
    R.check("B", "unit_gap_exact", gap(q(1)) == q(-6, 4))
    R.check("B", "unit_gap_certificate", 3 * 4 * 4 > 6 * 6)  # 48>36 => 4sqrt3-6>0
    findings["sign_verdicts"] = verdicts

    lo = q(Fraction(16, 6), Fraction(-5, 6))
    hi = q(4, Fraction(-3, 2))
    R.check("B", "interval_order",
            qsign(qsub(Rcrit, lo)) > 0 and qsign(qsub(q(Fraction(137, 100)), Rcrit)) > 0
            and qsign(qsub(hi, q(Fraction(137, 100)))) > 0)

    # 38-step Section-10 equality frame, cuts (22,13,8,7)
    cuts38 = cuts_centers(22, 13, 8, 7)
    R.check("A", "cuts38_card", len(cuts38) == 121)
    h38 = hull(cuts38)
    a38 = q(0, twice_area_axial(h38))
    p38 = perimeter_q(h38)
    R.check("A", "cuts38_steps", qint(p38) // 2 == 38 and qint(p38) % 2 == 0)
    R.check("B", "cuts38_value", qadd(a38, p38) == candidate(121, 38) == q(76, 202))
    excess = qsub(qadd(a38, p38), qadd(area_f, per_f))
    R.check("B", "uniform_gap_2_minus_sqrt3", excess == q(2, -1)
            and qsign(excess) > 0)
    findings["frame38"] = {"area": qstr(a38), "perimeter": qstr(p38),
                           "excess_at_rho1": qstr(excess)}

    # ---- C. quadratic-form descent tomography ----
    R.check("C", "form_mod3", all((x * x) % 3 in (0, 1) for x in range(3)))
    descent_instances = 0
    for x in range(-24, 25):
        for y in range(-24, 25):
            for z in range(-24, 25):
                f = form(x, y, z)
                if f % 9 == 0:
                    descent_instances += 1
                    if x % 3 or y % 3 or z % 3:
                        R.check("C", "descent_div3", False)
                    if form(x // 3, y // 3, z // 3) != f // 9:
                        R.check("C", "descent_value", False)
    R.check("C", "descent_exhaustive", descent_instances > 0)
    findings["descent_instances"] = descent_instances

    R.check("C", "D36_is_72", (36 + 3) ** 2 + 3 - 12 * 121 == 72)
    R.check("C", "72_is_9_times_8", 72 == 9 * 8 and 8 % 3 == 2)
    R.check("C", "no_form_72", representable(72, 8, 4) is None)
    # no frame with fewer than 37 steps at n=121
    min_ok = True
    for B in range(0, 37):
        D = (B + 3) ** 2 + 3 - 12 * 121
        if D >= 0:
            bx = math.isqrt(D)
            byz = math.isqrt(D // 3)
            if representable(D, bx, byz) is not None:
                min_ok = False
    R.check("C", "no_frame_below_37", min_ok)
    R.check("C", "D37_representable", form(1, 1, 7) == 151
            and (37 + 3) ** 2 + 3 - 12 * 121 == 151)
    R.check("C", "L_formula", math.isqrt(12 * 121 - 4) + 1 - 3 == 36)

    # discriminant identity for both frames and hex form for both cut sets
    R.check("C", "disc_first", (37 + 3) ** 2 + 3 == 12 * 121
            + form(12 + 13 - 2 * (10 + 3), 12 - 13, 10 - 3))
    R.check("C", "disc_full", (36 + 3) ** 2 + 3 == 12 * 122
            + form(12 + 13 - 2 * (9 + 5), 12 - 13, 9 - 5))
    # hex: (p+3)^2+3-12n = form(2a+b, b, t), a=x-y, b=y-z, t=s-(x+y+z)
    for (s, x, y, z, steps) in ((22, 10, 10, 9, 37), (22, 13, 8, 7, 38)):
        a, b, t = x - y, y - z, s - (x + y + z)
        R.check("C", "hex_disc_%d" % steps,
                (steps + 3) ** 2 + 3 - 12 * 121 == form(2 * a + b, b, t))
        R.check("C", "cut_count_%d" % steps,
                (s + 2) * (s + 1) - x * (x + 1) - y * (y + 1) - z * (z + 1) == 2 * 121)
        R.check("C", "cut_steps_%d" % steps, 3 * s - x - y - z == steps)

    # doubled-window sizes 14..161 (g=2 set)
    g2 = []
    for n in range(14, 162):
        h = math.isqrt(12 * n - 4) + 1
        d = h * h + 3 - 12 * n
        u, _ = strip9(d)
        eps = 1 if (u != d and u % 3 == 2) else 0
        p = h - 3 + eps
        dp = (p + 4) ** 2 + 3 - 12 * n
        up, jp = strip9(dp)
        if jp >= 1 and up % 3 == 2:
            g2.append(n)
    R.check("C", "doubled_window_set", g2 == [31, 55, 67, 85, 100, 139])
    findings["doubled_window_sizes"] = g2

    # ---- D. sibling exact probes ----
    # polyiamond long_run: 3*blocks < 2*count, count=n-leaves-2a+tip,
    # blocks<=14, leaves<=4, tip>=0, a<=b+2, a<=c+2, a+b+c=n-1.
    # Worst case tip=0, blocks=14, leaves=4, a maximal with 3a<=n+3.
    relax = {}
    for n in range(78, 86):
        amax = min(n - 1, (n + 3) // 3)
        mincount = n - 4 - 2 * amax
        relax[n] = {"a_max": amax, "min_count": mincount,
                    "strict": 3 * 14 < 2 * mincount}
    R.check("D", "long_run_strict_at_85", relax[85]["strict"])
    R.check("D", "long_run_relax_threshold",
            all(relax[n]["strict"] for n in range(82, 86))
            and not relax[81]["strict"])
    # equality witness at n=81: a=28,b=c=26,leaves=4,tip=0,blocks=14,count=21
    R.check("D", "long_run_eq_witness_81",
            28 + 26 + 26 == 80 and 28 <= 26 + 2 and 81 - 4 - 56 == 21
            and 3 * 14 == 2 * 21)
    findings["polyiamond_long_run_relaxation"] = relax
    # small-spectrum 69-cell arithmetic shadow
    R.check("D", "scalar69", 433 == 6 * 69 + 19)

    findings["tie"] = {
        "first_frame": {"p": 12, "q": 13, "l": 10, "h": 3, "steps": 37,
                        "area": qstr(area_f), "perimeter": qstr(per_f)},
        "corner_competitor": {"frame": [12, 13, 9, 5], "erased": [0, 9],
                              "area": qstr(area_c), "perimeter": qstr(per_c)},
        "gap_law": "Delta(rho) = (rho - R)*(2*sqrt(3)-6)",
        "R": qstr(Rcrit), "R_minpoly": "2*R^2 - 2*R - 1 = 0",
        "unit_disk_gap": qstr(gap(q(1))),
        "verdict": "corner strictly loses at rho=1, ties iff rho=R, wins iff rho>R",
        "global_optimality_at_R": "OPEN in parent; conditional in Supplements IV/V",
    }
    return findings


def run_single():
    R = Runner()
    findings = main_checks(R)
    summary = {"checks": R.checks, "failures": R.failures,
               "groups": R.groups, "findings": findings}
    return summary


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True)


def main():
    if "--single" in sys.argv:
        sys.stdout.write(canonical(run_single()) + "\n")
        return 0

    summary = run_single()
    if summary["failures"] != 0:
        sys.stderr.write("local failures: %d\n" % summary["failures"])
        return 1

    script = __file__
    modes = [
        ("plain", ["-I", "-B"]),
        ("optimize", ["-I", "-O", "-B"]),
        ("warnings", ["-I", "-B", "-W", "error"]),
    ]
    parity = {}
    shas = []
    for label, flags in modes:
        proc = subprocess.run([sys.executable] + flags + [script, "--single"],
                              capture_output=True, check=False)
        out = proc.stdout
        sha = hashlib.sha256(out).hexdigest()
        shas.append(sha)
        parsed = json.loads(out.decode("utf-8"))
        parity[label] = {"exit": proc.returncode, "stdout_sha256": sha,
                         "checks": parsed["checks"], "failures": parsed["failures"]}
        if proc.returncode != 0 or parsed["failures"] != 0:
            sys.stderr.write("mode %s failed\n" % label)
            return 1
    parity_pass = len(set(shas)) == 1
    if not parity_pass:
        sys.stderr.write("parity mismatch across modes\n")
        return 1

    cert = {
        "schema": "groemer.frontier.cert.v1",
        "problem": "Boroczky-Ruzsa Conjecture 1.4, groemer-disks 121-point tie",
        "arithmetic": "exact Z/Q via fractions.Fraction + math.isqrt; zero floats",
        "checks": summary["checks"],
        "failures": summary["failures"],
        "groups": summary["groups"],
        "findings": summary["findings"],
        "parity": {"modes": parity, "identical_stdout": parity_pass,
                   "stdout_sha256": shas[0]},
        "bare_asserts": 0,
    }
    blob = (json.dumps(cert, sort_keys=True, indent=2, ensure_ascii=True) + "\n")
    with open(CERT_NAME, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(blob)
    cert_sha = hashlib.sha256(blob.encode("utf-8")).hexdigest()
    sys.stdout.write(canonical({"checks": summary["checks"], "failures": 0,
                                "parity": "PASS", "cert_sha256": cert_sha}) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())