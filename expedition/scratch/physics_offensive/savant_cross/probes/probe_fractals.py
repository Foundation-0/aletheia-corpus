#!/usr/bin/env python3
"""EXP-PHYS-SAVANT-CROSS-1 / probe_fractals: exact-Q superradiance boundary of the Kerr
gravitational atom in Foundation-0/fractals.

TARGET (physics side): Foundation-0/fractals, gravitational-atom/atom.js:
    horizon(chi)  = { r: 1 + sqrt(max(0, 1-chi^2)), omega: chi/(2r) }      (units r_g = 1)
    omegaRg(n,a)  = a (1 - a^2/(2 n^2))                                   (leading order)
    grows(n,m,a,chi) = m > 0 && omegaRg(n,a) < m * horizon(chi).omega
    alphaMax(...) = bisection on [0, n sqrt(2/3)]
  The superradiance boundary for level (n, m) at spin chi is therefore the root of
      f(a) = a - a^3/(2 n^2) - m * Omega_H(chi),        Omega_H = chi / (2 (1 + sqrt(1-chi^2))),
  in the physical branch [0, n sqrt(2/3)) where omegaRg is strictly increasing.

MATH ARSENAL (math side):
  * Foundation-0/expedition Portal 16 Pillar 1 (Chandrasekhar exact-operator quintet):
    exact algebraic-special / Darboux factorization identities for black-hole
    perturbations, with the exact angular velocity / surface-gravity operator.
  * math0 P538 Q[i] Cayley scattering (tracker #54): S = (Z-I)(Z+I)^{-1} and
    I - S^dag S = 2(I+Y^dag)^{-1}(Y+Y^dag)(I+Y)^{-1};  the same Cayley transform
    C(A) = (I-A)(I+A)^{-1} is the horizon map  Omega_H = (1 - s)/(2 chi),  s = sqrt(1-chi^2)
    (rationalising chi/(2(1+s))).  continuum packages/schur-cayley carries the exact
    elimination certificates.

EXACT-OPERATOR TRIPLE:
  R = Kerr exterior horizon data (chi in [0,1], r_g = 1) carrying the physical
      superradiance pairing;
  T = leading-order level operator  a -> a - a^3/(2n^2)  against the Cayley horizon map
      Omega_H(chi) = C(sqrt(1-chi^2));
  C = zero locus f(a) = 0 in the monotone branch, certified by exact rational sign
      bracketing (and exactly algebraic at the golden point chi = 1, n = m = 1:
      a = (sqrt 5 - 1)/2 solves a^2 + a - 1 = 0).

TRANSFER TYPE: CROSS_THEOREM_BRAID.  HONEST GRADE: N0 -- superradiance at leading order is
BCP 2019 eq. 2.1 prior art; prior-art keywords "Kerr superradiance", "Cayley transform
horizon angular velocity", "golden ratio" to check before any N1 upgrade.

Exact arithmetic only: fractions.Fraction / int (plus an exact Q[sqrt 5] pair algebra for the
golden certificate).  No floats, no asserts, deterministic JSON.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction as Q
from math import isqrt

PROBE = "probe_fractals"
REPO = "Foundation-0/fractals"
TARGET = "gravitational-atom/atom.js horizon/omegaRg/grows/alphaMax superradiance boundary"
MATH_SOURCE = ("expedition Portal 16 (Chandrasekhar exact BH operator quintet) + math0 P538 "
               "Cayley scattering (N2 exact Q[i] identity)")

CHECKS = 0
FAILURES = []


def require(cond: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(label)


# ------------------------------------------------------------------ exact Q[sqrt(5)] pairs
# element p + q sqrt(5)
def q5_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q5_mul(x, y):
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q5_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def q5_is_zero(x):
    return x[0] == 0 and x[1] == 0


Q5_ZERO = (Q(0), Q(0))
Q5_ONE = (Q(1), Q(0))


# ------------------------------------------------------------------ fractals repo formulas
def horizon(chi):
    """atom.js horizon(chi) for chi in [0,1]: returns (r_plus, Omega_H) exactly when
    1 - chi^2 is a rational square (Pythagorean chi)."""
    sq = 1 - chi * chi
    num, den = sq.numerator, sq.denominator
    rn, rd = isqrt(num), isqrt(den)
    if rn * rn != num or rd * rd != den:
        raise ValueError("chi is not Pythagorean: 1-chi^2 is not a rational square")
    s = Q(rn, rd)
    r_plus = 1 + s
    return r_plus, chi / (2 * r_plus), s


def omega_rg(n, alpha):
    """atom.js omegaRg(n, alpha) = alpha (1 - alpha^2/(2 n^2))."""
    return alpha - alpha ** 3 / (2 * n * n)


def grows(n, m, alpha, omega_h):
    """atom.js grows(n, m, alpha, chi) = m > 0 && omegaRg < m * Omega_H."""
    return m > 0 and omega_rg(n, alpha) < m * omega_h


def branch_hi(n):
    """A rational upper bound strictly inside the monotone branch alpha < n sqrt(2/3)."""
    scale = 10 ** 18
    hi = Q(isqrt((2 * n * n * scale * scale) // 3), scale)
    while hi * hi >= Q(2 * n * n, 3):
        hi -= Q(1, scale)
    require(hi > 0 and hi * hi < Q(2 * n * n, 3), f"branch bound for n={n}")
    return hi


def bracket(n, m, omega_h, steps=96):
    """Exact sign-bracketing of f(a) = omegaRg(n,a) - m Omega_H on [0, hi]."""
    hi = branch_hi(n)

    def f(a):
        return omega_rg(n, a) - m * omega_h

    if not (f(Q(0)) < 0 and f(hi) > 0):
        return None
    lo = Q(0)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    require(f(lo) < 0 < f(hi), f"final bracket signs n={n} m={m}")
    return lo, hi


def run():
    cases = [
        (1, 1, 3, 4, 5),
        (1, 1, 5, 12, 13),
        (2, 1, 3, 4, 5),
        (1, 2, 3, 4, 5),
        (3, 2, 8, 15, 17),
    ]
    brackets = {}
    for n, m, a, b, c in cases:
        require(a * a + b * b == c * c, f"Pythagorean triple ({a},{b},{c})")
        chi = Q(a, c)
        r_plus, omega_h, s = horizon(chi)
        require(r_plus == 1 + s, f"r_plus = 1+s (chi={chi})")
        # Cayley transform identity  chi/(2(1+s)) == (1-s)/(2 chi)
        require(omega_h == (1 - s) / (2 * chi), f"Cayley horizon identity (chi={chi})")
        # monotonicity of omegaRg on the branch
        hi = branch_hi(n)
        require(1 - 3 * hi * hi / (2 * n * n) > 0, f"omegaRg strictly increasing on branch n={n}")
        br = bracket(n, m, omega_h)
        require(br is not None, f"superradiance boundary exists (n={n},m={m},chi={chi})")
        if br is not None:
            lo, hi2 = br
            require(grows(n, m, lo, omega_h), f"grows below boundary (n={n},m={m},chi={chi})")
            require(not grows(n, m, hi2, omega_h), f"no growth above boundary (n={n},m={m},chi={chi})")
            brackets[f"n={n},m={m},chi={chi}"] = {"lo": str(lo), "hi": str(hi2),
                                                  "width": str(hi2 - lo)}

    # ---- exact golden point (n, m, chi) = (1, 1, 1)
    r_plus, omega_h, s = horizon(Q(1))
    require(r_plus == 1 and omega_h == Q(1, 2), "chi=1 horizon r_plus=1, Omega_H=1/2")
    alpha = (Q(-1, 2), Q(1, 2))                       # (sqrt 5 - 1)/2
    alpha2 = q5_mul(alpha, alpha)
    alpha3 = q5_mul(alpha2, alpha)
    require(q5_is_zero(q5_sub(q5_add(alpha2, alpha), Q5_ONE)), "golden alpha^2+alpha-1=0")
    lhs = q5_sub(alpha, (alpha3[0] / 2, alpha3[1] / 2))
    require(lhs == (Q(1, 2), Q(0)), "golden alpha - alpha^3/2 = 1/2 exactly")
    # the competing root 1 of the same cubic lies outside the monotone branch
    require(Q(1) - Q(1) ** 3 / 2 == Q(1, 2), "alpha=1 is the second root of the same cubic")
    require(Q(1) * Q(1) > Q(2, 3), "alpha=1 lies outside the branch alpha < sqrt(2/3)")
    golden_bracket = bracket(1, 1, Q(1, 2))
    require(golden_bracket is not None, "golden boundary bracketed")
    lo, hi = golden_bracket
    # exact lo < (sqrt5-1)/2 < hi  without floats
    lo_ok = (2 * lo + 1 < 0) or ((2 * lo + 1) * (2 * lo + 1) < 5)
    hi_ok = 5 < (2 * hi + 1) * (2 * hi + 1)
    require(lo_ok and hi_ok, "golden alpha inside certified bracket")

    # ---- matched null controls
    chi = Q(3, 5)
    _, omega_h, _ = horizon(chi)
    require(all(not grows(3, 0, alpha, omega_h) for alpha in (Q(1, 10), Q(1, 2), Q(2))),
            "null m=0: no superradiance at any alpha")
    require(all(not grows(3, 1, alpha, Q(0)) for alpha in (Q(1, 10), Q(1, 2), Q(2))),
            "null chi=0: Omega_H=0, no superradiance")
    _, omega_one, _ = horizon(Q(1))
    require(bracket(1, 1, 2 * omega_one) is None,
            "null doubled spin at chi=1: boundary equation has no root on the branch (sharp obstruction)")

    verdict = "PROMOTE_TO_STAGE2" if not FAILURES else "FALSIFIED"
    payload = {
        "probe": PROBE,
        "repo": REPO,
        "target": TARGET,
        "math_source": MATH_SOURCE,
        "transfer_type": "CROSS_THEOREM_BRAID",
        "grade": "N0",
        "verdict": verdict,
        "checks": CHECKS,
        "failures": FAILURES,
        "exact_numbers": {
            "boundary_brackets": brackets,
            "golden": {"n": 1, "m": 1, "chi": 1, "alpha_exact": "(sqrt5-1)/2",
                        "minimal_polynomial": "a^2+a-1", "omega_at_boundary": "1/2",
                        "competing_root": 1, "competing_root_in_branch": False},
        },
        "null_controls": {
            "zero_spin": "Omega_H=0 => no growth",
            "zero_azimuthal": "m=0 => no growth",
            "doubled_spin": "no root on branch (obstruction)",
        },
        "kill_gate": {"rule": "any exact mismatch => FALSIFIED", "triggered": bool(FAILURES)},
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    payload["payload_sha256"] = hashlib.sha256(blob).hexdigest()
    print(json.dumps(payload, sort_keys=True, indent=2))


if __name__ == "__main__":
    run()
