#!/usr/bin/env python3
"""vector1_q8sq_hunt.py — hunt for an exact collision pair with DISTINCT Q8^2
(kill gate for Strike-3, sharpened by oracle seq 102).

Insight (oracle seq 102): along the escaping directions the dataset deltas are
exactly QUADRATIC (even in t) while Q8 is exactly LINEAR (odd) for single
coordinates e60/e70/e80. In the 3-variable span of {e60,e70,e80} the dataset
was verified exactly quadratic in (t1,t2,t3) on a 216-point grid
(solve_strike3.py) — hence even in the joint variable — while Q8 was NOT
exactly linear on that grid (higher-order terms exist). If Q8 has any EVEN
part in that span, then for v with linear part L(v) != 0 and even part E(v) != 0:
    Q8(p0+v) = L+E+...,  Q8(p0-v) = -L+E-...  =>  Q8^2 DIFFERS
while dataset(p0+v) == dataset(p0-v) (even) => EXACT COLLISION with distinct
Q8^2 => KILL GATE MET.

This script checks, exactly, for small integer v in the span (and extended with
other exactly-quadratic directions): dataset(p0+v) == dataset(p0-v) AND
Q8(p0+v)^2 != Q8(p0-v)^2. Stdlib, int+Fraction, zero floats, fail-closed."""
import sys
from fractions import Fraction
from itertools import product
sys.path.insert(0, '.')

import explore_strike3 as E
import rank_strike3 as R

CHECKS = []


def check(name, cond):
    CHECKS.append((name, bool(cond)))
    if not cond:
        raise ValueError("FAIL: " + name)


def main():
    e = E.unit
    A0 = E.mk((1, 0, -1))
    B0 = E.mk((0, 0, 0), e(0), e(0), e(1))
    C0 = E.mk((0, 0, 0), e(2), e(4), e(6))
    p0 = R.coords(A0, B0, C0)
    D0 = R.dataset_full(A0, B0, C0)
    Q0 = E.Q8(A0, B0, C0)
    check("Q8(p0) = 0", Q0 == 0)

    def evaluate(v):
        """Return (D(p0+v), D(p0-v), Q8(p0+v), Q8(p0-v)) exactly."""
        pp = [p0[i] + v[i] for i in range(81)]
        pm = [p0[i] - v[i] for i in range(81)]
        Ap, Bp, Cp = R.uncoords(pp)
        Am, Bm, Cm = R.uncoords(pm)
        return (R.dataset_full(Ap, Bp, Cp), R.dataset_full(Am, Bm, Cm),
                E.Q8(Ap, Bp, Cp), E.Q8(Am, Bm, Cm))

    def unit_vec(j, c=Fraction(1)):
        v = [Fraction(0)] * 81
        v[j] = c
        return v

    # candidate directions: the three Q8-varying coords plus the other
    # exactly-quadratic single coords found by scan_dirs_strike3.py
    quad_coords = [6, 16, 26, 33, 34, 37, 40, 43, 45, 49, 51, 53, 60, 70, 80]

    found = []
    tested = 0
    # Stage 1: v in span{e60,e70,e80} with small integer coefficients
    for t1, t2, t3 in product(range(-2, 3), repeat=3):
        if (t1, t2, t3) == (0, 0, 0):
            continue
        v = [Fraction(0)] * 81
        v[60] = Fraction(t1)
        v[70] = Fraction(t2)
        v[80] = Fraction(t3)
        Dp, Dm, Qp, Qm = evaluate(v)
        tested += 1
        if Dp == Dm:
            if Qp ** 2 != Qm ** 2:
                found.append(("span3", (t1, t2, t3), Qp, Qm))
                print("KILL GATE CANDIDATE: v=(%d,%d,%d) on (e60,e70,e80): "
                      "dataset collides, Q8 = %s vs %s, Q8^2 = %s vs %s"
                      % (t1, t2, t3, Qp, Qm, Qp ** 2, Qm ** 2))
            else:
                # record even-part structure for diagnosis
                pass
    print("stage 1: %d candidates in span{e60,e70,e80} tested, %d colliding pairs with distinct Q8^2"
          % (tested, len(found)))

    # Stage 2: v = e60 + c*e_j for the other quadratic coords (cross terms may
    # give Q8 an even part while dataset stays even)
    tested2 = 0
    for j in quad_coords:
        if j in (60, 70, 80):
            continue
        for c in (Fraction(1), Fraction(-1), Fraction(2), Fraction(-2), Fraction(1, 2), Fraction(-1, 2)):
            v = unit_vec(60)
            v[j] += c
            Dp, Dm, Qp, Qm = evaluate(v)
            tested2 += 1
            if Dp == Dm and Qp ** 2 != Qm ** 2:
                found.append(("e60+%s e%d" % (c, j), None, Qp, Qm))
                print("KILL GATE CANDIDATE: v = e60 + %s e%d: dataset collides, Q8 = %s vs %s"
                      % (c, j, Qp, Qm))
    print("stage 2: %d candidates tested, total candidates %d" % (tested2, len(found)))

    # Stage 3: pairs within span{e60,e70,e80} PLUS one extra quadratic coord
    tested3 = 0
    for j in quad_coords:
        if j in (60, 70, 80):
            continue
        for (t1, t2, t3) in ((1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1), (1, -1, 0), (1, 0, -1)):
            for c in (Fraction(1), Fraction(-1)):
                v = [Fraction(0)] * 81
                v[60] = Fraction(t1)
                v[70] = Fraction(t2)
                v[80] = Fraction(t3)
                v[j] += c
                Dp, Dm, Qp, Qm = evaluate(v)
                tested3 += 1
                if Dp == Dm and Qp ** 2 != Qm ** 2:
                    found.append(("span3+e%d" % j, (t1, t2, t3, c), Qp, Qm))
                    print("KILL GATE CANDIDATE: v = (%d,%d,%d) on (e60,e70,e80) + %s e%d: Q8 = %s vs %s"
                          % (t1, t2, t3, c, j, Qp, Qm))
    print("stage 3: %d candidates tested, total candidates %d" % (tested3, len(found)))

    # diagnosis: is Q8 even/odd structured in the 3-span? print Q8(p0+v) and
    # Q8(p0-v) for a few v to see the even part
    print("\ndiagnosis — Q8(p0+v) vs Q8(p0-v) for small v in span{e60,e70,e80}:")
    for (t1, t2, t3) in ((1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1), (2, 1, 0), (1, 2, 0)):
        v = [Fraction(0)] * 81
        v[60] = Fraction(t1)
        v[70] = Fraction(t2)
        v[80] = Fraction(t3)
        Dp, Dm, Qp, Qm = evaluate(v)
        print("  v=(%d,%d,%d): D collides=%s, Q8+=%s, Q8-=%s, Q8+^2=%s, Q8-^2=%s, equal-squares=%s"
              % (t1, t2, t3, Dp == Dm, Qp, Qm, Qp ** 2, Qm ** 2, Qp ** 2 == Qm ** 2))

    npass = sum(1 for _, ok in CHECKS if ok)
    print("\nSUMMARY: %d PASS, %d FAIL; kill-gate candidates found: %d" % (npass, len(CHECKS) - npass, len(found)))
    if found:
        print("RESULT: KILL GATE CANDIDATE(S) FOUND — verify and seal")
        for f in found:
            print("  ", f)
    else:
        print("RESULT: no distinct-Q8^2 collision found in tested families")
    import hashlib
    print("SHA256-SELF: " + hashlib.sha256(open(__file__, "rb").read()).hexdigest())


if __name__ == "__main__":
    main()
