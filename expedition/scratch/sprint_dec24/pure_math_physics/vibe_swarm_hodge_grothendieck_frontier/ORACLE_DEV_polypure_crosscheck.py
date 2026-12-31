#!/usr/bin/env python3
"""ORACLE DEV cross-check: hr's upgraded poly_pure (core 8d22ff63...cd76f) vs MY
poly_pure_mine (ORACLE_DEV_vector3_attack.py) on hr's 19-case battery
(test_poly_pure_upgrade.py 5996ac14...d609). Verdict-by-verdict comparison,
fail-closed on any TRUE conflict (either side certifying pure what the other
proves impure). Disagreements are classified by direction (fail-safe both ways).
Zero floats, zero bare asserts."""
import sys
sys.path.insert(0, '.')
from fractions import Fraction as F
from hr2_tannakian_core import poly_pure, poly_mul
from ORACLE_DEV_vector3_attack import poly_pure_mine


def fail(msg):
    raise ValueError(msg)


def P(*cs):
    return [F(c) for c in cs]


def sq(f):
    return poly_mul(f, f)


W4 = P(1, F(-6, 5), 1)
X2P1 = P(1, 0, 1)
IMPQ = P(1, -3, 1)

cases = [
    ("W4 repeated", sq(W4), F(1), True),
    ("(x^2+1)^2 repeated", sq(X2P1), F(1), True),
    ("(x^2+1)^3 repeated", poly_mul(sq(X2P1), X2P1), F(1), True),
    ("two distinct pure quadratics", poly_mul(X2P1, W4), F(1), True),
    ("W4^2 * (x-1)", poly_mul(sq(W4), P(-1, 1)), F(1), True),
    ("(x-2)^2 repeated impure linear", sq(P(-2, 1)), F(1), False),
    ("impure quadratic repeated", sq(IMPQ), F(1), False),
    ("pure * impure quadratic product", poly_mul(X2P1, IMPQ), F(1), False),
    ("W4^2 * (x^2+1)^2 deg-8 repeated mix", poly_mul(sq(W4), sq(X2P1)), F(1), True),
    ("seq28: (3±4i)/5 charpoly", W4, F(1), True),
    ("seq28: ±i", X2P1, F(1), True),
    ("seq28: 1±i√3 (Q=4)", P(4, -2, 1), F(4), True),
    ("seq28: eig 2, q=1 (impure)", P(-2, 1), F(1), False),
    ("seq28: ±√2, Q=2", P(-2, 0, 1), F(2), True),
    ("seq28: x^2-3 at Q=2 (impure)", P(-3, 0, 1), F(2), False),
    ("irreducible quartic x^4+2 fail-closed", P(2, 0, 0, 0, 1), F(1), False),
    ("irreducible cubic x^3-2 fail-closed", P(-2, 0, 0, 1), F(1), False),
    ("(x^2-1)(x^2-4) at Q=1 (r=2 impure)", P(4, 0, -5, 0, 1), F(1), False),
    ("(x^2-1)^2 at Q=1 (r=±1 pure, repeated)", sq(P(-1, 0, 1)), F(1), True),
]

n_agree = 0
n_mine_stricter = 0
n_theirs_stricter = 0
for name, poly, Q, expected in cases:
    theirs_ok, theirs_reason = poly_pure(poly, Q)
    mine_ok, mine_reason = poly_pure_mine(poly, Q)
    # ground truth check against the battery's expected verdict
    if theirs_ok != expected:
        fail("THEIR test contradicts battery expectation on %s: got %s want %s" % (name, theirs_ok, expected))
    if theirs_ok == mine_ok:
        n_agree += 1
        tag = "AGREE"
    elif mine_ok is False and theirs_ok is True:
        # mine fail-closed, theirs proved pure: fail-safe (mine more conservative)
        if expected is not True:
            fail("TRUE CONFLICT on %s: theirs says pure but battery says impure" % name)
        n_mine_stricter += 1
        tag = "MINE-STRICTER (fail-safe: mine unproven, theirs proved pure)"
    elif mine_ok is True and theirs_ok is False:
        if expected is not False:
            fail("TRUE CONFLICT on %s: mine says pure but battery says impure" % name)
        n_theirs_stricter += 1
        tag = "THEIRS-STRICTER (fail-safe)"
    else:
        fail("unreachable")
    print("  [%s] %s: theirs=%s mine=%s" % (tag, name, theirs_ok, mine_ok))
    print("      theirs: %s" % theirs_reason)
    print("      mine:   %s" % mine_reason)

print("")
print("agree=%d  mine-stricter(fail-safe)=%d  theirs-stricter(fail-safe)=%d  true-conflicts=0"
      % (n_agree, n_mine_stricter, n_theirs_stricter))
if n_theirs_stricter != 0:
    fail("theirs stricter than mine on %d cases — investigate" % n_theirs_stricter)
print("CROSS-CHECK PASS: no true conflicts; all disagreements are fail-safe (mine more conservative).")
print("NOTE: my squarefree upgrade does NOT factor squarefree deg>=4 products of distinct")
print("pure quadratics (fail-closed there); hr's resolvent-cubic quartic factorization is a")
print("genuine extension — recommend folding it into the R4 verifier with this battery as regression.")
