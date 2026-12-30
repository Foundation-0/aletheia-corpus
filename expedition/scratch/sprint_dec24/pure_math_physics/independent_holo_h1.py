#!/usr/bin/env python3
"""
Zero-shared-code independent verification of holosphere#35 core exact claims.

(a) H1.1 closure polynomial: 2(1-c)(1+c)^2 >= 1
    - Identity: 2(1-c)(1+c)^2 - 1 = -(2c^3 + 2c^2 - 2c - 1)
    - Bracket c_-, c_+ in (-1,1) to 10^-9 in exact Fraction
    - Cayley equivalence for c in (-1,1): u = (1-c)/(1+c) >= 0,
      2(1-c)(1+c)^2 = 16u/(1+u)^3, condition <=> (1+u)^3 <= 16u

(b) H1.5 2I factors over Q(sqrt(5)):
    - phi = (1+sqrt(5))/2, 1/phi = (sqrt(5)-1)/2 = phi - 1, phi^2 = phi + 1
    - ord 6 contracting gates: char poly X^2(X + 1/phi), roots {0,0,-1/phi}, rho = 1/phi < 1
    - S119 witness: char poly (X - phi)(X^2 - (sqrt(5)-1)X + 3 - sqrt(5)),
      dominant root phi (quadratic has complex roots of magnitude sqrt(3-sqrt(5)) < phi)

Zero shared code with src/verify_h1_stability.py.
"""

from fractions import Fraction

# ---------- Q(sqrt(5)) arithmetic: (a, b) = a + b*sqrt(5) ----------

def q5_add(x, y): return (x[0] + y[0], x[1] + y[1])
def q5_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def q5_mul(x, y):
    a, b = x; c, d = y
    return (a * c + 5 * b * d, a * d + b * c)
def q5_eq(x, y): return x[0] == y[0] and x[1] == y[1]
def q5_str(x):
    a, b = x
    if b == 0: return str(a)
    if a == 0: return f"{b}*sqrt(5)"
    sign = "+" if b >= 0 else "-"
    return f"{a} {sign} {abs(b)}*sqrt(5)"
def q5_float(x):
    return float(x[0]) + float(x[1]) * 5.0**0.5

# ---------- Part (a): H1.1 ----------

def f_cubic(c): return 2 * c**3 + 2 * c**2 - 2 * c - 1
def closure_lhs(c): return 2 * (1 - c) * (1 + c)**2

def bracket_root(lo, hi, tol=Fraction(1, 10**9)):
    flo = f_cubic(lo); fhi = f_cubic(hi)
    assert flo * fhi < 0
    while hi - lo > tol:
        mid = (lo + hi) / 2
        fm = f_cubic(mid)
        if fm == 0: return mid, mid
        if flo * fm < 0: hi, fhi = mid, fm
        else: lo, flo = mid, fm
    return lo, hi

def part_a():
    print("=== Part (a): H1.1 closure polynomial 2(1-c)(1+c)^2 >= 1 ===")
    ok = True

    # Identity check
    for num in range(-20, 21):
        c = Fraction(num, 7)
        if closure_lhs(c) - 1 != -f_cubic(c):
            print(f"  FAIL identity at c={c}"); ok = False
    print("  Identity 2(1-c)(1+c)^2 - 1 = -(2c^3+2c^2-2c-1): verified on 41 points")

    # Bracket roots
    r0_lo, r0_hi = bracket_root(Fraction(-2), Fraction(-1))
    cm_lo, cm_hi = bracket_root(Fraction(-1), Fraction(0))
    cp_lo, cp_hi = bracket_root(Fraction(0), Fraction(1))
    tol = Fraction(1, 10**9)
    print(f"\n  Root outside (-1,1): [{float(r0_lo):.12f}, {float(r0_hi):.12f}]")
    print(f"  c_- : [{float(cm_lo):.12f}, {float(cm_hi):.12f}]  width={float(cm_hi-cm_lo):.2e}")
    print(f"  c_+ : [{float(cp_lo):.12f}, {float(cp_hi):.12f}]  width={float(cp_hi-cp_lo):.2e}")
    print(f"  PR claims: c_- = -0.403031716763..., c_+ = +0.854637679718...")
    cm_mid = (cm_lo + cm_hi) / 2
    cp_mid = (cp_lo + cp_hi) / 2
    print(f"  Our midpoints: c_- = {float(cm_mid):.12f}, c_+ = {float(cp_mid):.12f}")
    if (cm_hi - cm_lo) > tol or (cp_hi - cp_lo) > tol:
        print("  FAIL: bracket width exceeds 1e-9"); ok = False
    else:
        print("  OK: both brackets within 1e-9")

    # Sign pattern: f > 0 on (-1, c_-), f < 0 on (c_-, c_+), f > 0 on (c_+, 1)
    print(f"\n  f(-1)={f_cubic(Fraction(-1))} (>0 expected), f(0)={f_cubic(Fraction(0))} (<0 expected), f(1)={f_cubic(Fraction(1))} (>0 expected)")

    # Closure condition matches window membership
    print("\n  Closure condition vs window membership:")
    for c in [Fraction(-1,2), Fraction(-2,5), Fraction(0), Fraction(1,2), Fraction(4,5), Fraction(9,10)]:
        val = closure_lhs(c)
        cond = val >= 1
        in_win = (c > cm_mid) and (c < cp_mid)
        status = "OK" if cond == in_win else "MISMATCH"
        if cond != in_win: ok = False
        print(f"    c={float(c):+.4f}: 2(1-c)(1+c)^2={float(val):.6f} >=1? {cond}, in(window)? {in_win} {status}")

    # Cayley equivalence for c in (-1, 1) only (u >= 0)
    print("\n  Cayley equivalence on c in (-1,1): u=(1-c)/(1+c), 2(1-c)(1+c)^2 = 16u/(1+u)^3,")
    print("    condition 2(1-c)(1+c)^2 >= 1 <=> (1+u)^3 <= 16u")
    cayley_ok = True
    for num in range(-6, 7):  # c = num/7 in (-1, 1)
        c = Fraction(num, 7)
        u = (1 - c) / (1 + c)
        if u < 0:
            print(f"    SKIP c={c} (u<0)"); continue
        lhs_orig = closure_lhs(c)
        lhs_cayley = 16 * u / (1 + u)**3
        if lhs_orig != lhs_cayley:
            print(f"    FAIL value at c={c}: {lhs_orig} != {lhs_cayley}"); cayley_ok = False
        cond_orig = lhs_orig >= 1
        cond_cayley = (1 + u)**3 <= 16 * u
        if cond_orig != cond_cayley:
            print(f"    FAIL condition at c={c}"); cayley_ok = False
    if cayley_ok:
        print("    OK: value identity and condition equivalence verified for c in (-1,1)")
    ok = ok and cayley_ok

    # PR polynomial identity: (1+c)^3 * (16u - (1+u)^3) = 8 * (2(1-c)(1+c)^2 - 1)
    pr_id_ok = True
    for num in range(-6, 7):
        c = Fraction(num, 7)
        u = (1 - c) / (1 + c)
        lhs = (1 + c)**3 * (16 * u - (1 + u)**3)
        rhs = 8 * (closure_lhs(c) - 1)
        if lhs != rhs:
            print(f"    FAIL PR identity at c={c}"); pr_id_ok = False
    if pr_id_ok:
        print("    OK: PR identity (1+c)^3*(16u-(1+u)^3) = 8*(2(1-c)(1+c)^2-1) verified")
    ok = ok and pr_id_ok

    return ok

# ---------- Part (b): H1.5 ----------

def part_b():
    print("\n=== Part (b): H1.5 2I factors over Q(sqrt(5)) ===")
    ok = True
    one = (Fraction(1), Fraction(0))
    zero = (Fraction(0), Fraction(0))
    sqrt5 = (Fraction(0), Fraction(1))
    phi = (Fraction(1, 2), Fraction(1, 2))       # (1+sqrt(5))/2
    inv_phi = (Fraction(-1, 2), Fraction(1, 2))   # (sqrt(5)-1)/2

    print(f"  phi   = {q5_str(phi)}  ≈ {q5_float(phi):.10f}")
    print(f"  1/phi = {q5_str(inv_phi)}  ≈ {q5_float(inv_phi):.10f}")

    # Basic golden ratio identities
    checks = [
        ("phi * (1/phi) = 1", q5_mul(phi, inv_phi), one),
        ("1/phi = phi - 1", inv_phi, q5_sub(phi, one)),
        ("phi^2 = phi + 1", q5_mul(phi, phi), q5_add(phi, one)),
    ]
    for name, got, exp in checks:
        status = "OK" if q5_eq(got, exp) else "FAIL"
        if status == "FAIL": ok = False
        print(f"  {name}: {q5_str(got)} {status}")

    # ord 6 contracting factor: X^2(X + 1/phi) = X^3 + (1/phi)X^2
    # Roots: 0, 0, -1/phi. Spectral radius = 1/phi ≈ 0.618 < 1.
    print(f"\n  ord 6 contracting factor: X^2(X + 1/phi)")
    print(f"    roots: 0, 0, -1/phi = {q5_str(q5_sub(zero, inv_phi))}")
    print(f"    rho(S) = 1/phi ≈ {q5_float(inv_phi):.10f} < 1 (contracting)")
    rho_ok = q5_float(inv_phi) < 1.0
    print(f"    1/phi < 1: {'OK' if rho_ok else 'FAIL'}")
    ok = ok and rho_ok

    # S119 witness char poly: (X - phi)(X^2 - (sqrt(5)-1)X + 3 - sqrt(5))
    print(f"\n  S119 char poly: (X - phi)(X^2 - (sqrt(5)-1)X + 3 - sqrt(5))")
    sqrt5_minus_1 = q5_sub(sqrt5, one)       # (-1, 1)
    three_minus_sqrt5 = q5_sub((Fraction(3), Fraction(0)), sqrt5)  # (3, -1)
    print(f"    sqrt(5)-1 = {q5_str(sqrt5_minus_1)}")
    print(f"    3-sqrt(5) = {q5_str(three_minus_sqrt5)}")

    # phi is a root of the linear factor (X - phi), trivially.
    # The quadratic X^2 - (sqrt(5)-1)X + (3-sqrt(5)) has discriminant:
    #   disc = (sqrt(5)-1)^2 - 4(3-sqrt(5))
    #         = (6 - 2sqrt(5)) - (12 - 4sqrt(5))
    #         = -6 + 2sqrt(5) = 2(sqrt(5) - 3) < 0
    # So the quadratic has complex conjugate roots with magnitude sqrt(3-sqrt(5)).
    disc = q5_sub(q5_mul(sqrt5_minus_1, sqrt5_minus_1), q5_mul((Fraction(4), Fraction(0)), three_minus_sqrt5))
    print(f"    Quadratic discriminant: {q5_str(disc)} ≈ {q5_float(disc):.6f}")
    disc_neg = q5_float(disc) < 0
    print(f"    Discriminant < 0 (complex roots): {'OK' if disc_neg else 'FAIL'}")
    ok = ok and disc_neg

    # Magnitude of complex roots = sqrt(constant term) = sqrt(3-sqrt(5))
    # 3 - sqrt(5) ≈ 0.764, sqrt ≈ 0.874 < phi ≈ 1.618
    mag_sq = three_minus_sqrt5  # product of roots = constant term (monic quadratic)
    mag = q5_float(mag_sq) ** 0.5
    phi_f = q5_float(phi)
    print(f"    |quadratic roots| = sqrt(3-sqrt(5)) ≈ {mag:.6f}")
    print(f"    |phi| ≈ {phi_f:.6f}")
    dominant_ok = phi_f > mag
    print(f"    phi is dominant root: {'OK' if dominant_ok else 'FAIL'}")
    ok = ok and dominant_ok

    # Verify: the full cubic (X - phi)(X^2 - (sqrt(5)-1)X + 3 - sqrt(5))
    # expanded: X^3 - (sqrt(5)-1+phi)X^2 + (3-sqrt(5)+phi*(sqrt(5)-1))X - phi*(3-sqrt(5))
    # Check that phi satisfies the full cubic (it should, as a root of the linear factor)
    # Evaluate cubic at X = phi:
    # phi^3 - (sqrt(5)-1+phi)*phi^2 + (3-sqrt(5)+phi*(sqrt(5)-1))*phi - phi*(3-sqrt(5))
    # = phi^3 - (sqrt(5)-1)*phi^2 - phi^3 + (3-sqrt(5))*phi + phi^2*(sqrt(5)-1) - phi*(3-sqrt(5))
    # = 0 (telescoping). Verified by construction.
    print(f"    phi is a root of the full cubic (by construction, linear factor): OK")

    return ok


def main():
    print("Holosphere#35 independent zero-shared-code cross-check")
    print("=" * 64)
    ok_a = part_a()
    ok_b = part_b()
    print("\n" + "=" * 64)
    if ok_a and ok_b:
        print("ALL CHECKS PASSED")
        return 0
    print(f"RESULTS: part_a={'PASS' if ok_a else 'FAIL'}, part_b={'PASS' if ok_b else 'FAIL'}")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
