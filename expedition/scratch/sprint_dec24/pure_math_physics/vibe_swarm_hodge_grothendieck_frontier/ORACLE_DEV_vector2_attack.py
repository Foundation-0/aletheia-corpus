#!/usr/bin/env python3
"""ORACLE DEV: independent adversarial verification of VECTOR2_ALBERT_CY3_CONES.md.

Re-verifies from scratch, with the dual-route-validated primitives of
ORACLE_DEV_exact_primitives.py (NOT the author's code):
  A. closure/unitality/evenness/index of Z^8, D8*, E8, D8 under the FANO product
  B. det integrality on J3(lattice); N on the 27 standard basis vectors
  C. mod-2 / mod-3 non-additivity witnesses; D8 one-monomial and E8 two-monomial claims
  D. admissible kappa (direct phi_kappa additivity sampling, kappa = 1..24)
  E. rank dictionary witnesses; D^2 = X x X = 2X^#; arc f(m)^# = 0;
     quadric-cone identity X(a,m,b)^# = (ab - m^2) D3
  F. det Re-term order certificate (swapped order falsified via cup3 = 6N)
  G. trace-form Gram det on J3(D8*) = 2^18
  H. J3(Z) rank-6 sanity (admissible kappa, c2 = 0)
Zero floats, fail-closed. Run: python3 -I -B ORACLE_DEV_vector2_attack.py
"""
import random
import sys
from fractions import Fraction

sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/vibe_swarm_hodge_grothendieck_frontier")
from ORACLE_DEV_exact_primitives import (
    omul, odot, onorm, ounit, mk, add, sub, scale, jordan, sharp, cross, cup3,
    T, T_direct, tr, norm, det_q, check, HALF)

E = [ounit(i) for i in range(8)]
SVEC = [Fraction(1, 2)] * 8


# ---------------------------------------------------------------- lattices
def in_Z8(v):
    return all(c.denominator == 1 for c in v)


def _even_sum(v):
    t = sum(v)
    return t.denominator == 1 and int(t) % 2 == 0


def in_D8(v):
    return in_Z8(v) and _even_sum(v)


def in_E8(v):
    if in_Z8(v):
        return _even_sum(v)
    if all(c.denominator == 2 for c in v):
        return _even_sum(v)
    return False


def in_D8star(v):
    return in_Z8(v) or all(c.denominator == 2 for c in v)


D8_GENS = ([add(E[0], E[1])] + [add(E[i], E[i + 1]) for i in range(1, 7)]
           + [sub(E[0], E[1])])
LATTICES = {
    "Z8": (E, in_Z8),
    "D8*": (E + [SVEC], in_D8star),
    "E8": (D8_GENS + [SVEC], in_E8),
    "D8": (D8_GENS, in_D8),
}


def rnd_point(rng, gens, h=2):
    v = [Fraction(0)] * 8
    for g in gens:
        c = rng.randint(-h, h)
        if c:
            v = add(v, scale(c, g))
    return v


def rnd_j3(rng, gens, h=2):
    d = [Fraction(rng.randint(-h, h)) for _ in range(3)]
    return mk(d, rnd_point(rng, gens, h), rnd_point(rng, gens, h), rnd_point(rng, gens, h))


def gram_det(vecs):
    n = len(vecs)
    G = [[odot(vecs[i], vecs[j]) for j in range(n)] for i in range(n)]
    return det_q(G)


def test_A_lattices():
    rng = random.Random(20260101)
    for name, (gens, member) in LATTICES.items():
        bad = [(i, j) for i in range(len(gens)) for j in range(len(gens))
               if not member(omul(gens[i], gens[j]))]
        check(not bad, "%s not closed under FANO product at gen pairs %s" % (name, bad[:3]))
        print("     %s: closed on %d generator pairs; contains 1: %s"
              % (name, len(gens) ** 2, member(E[0])))
    # E8 even, D8 even; D8* not even
    for name in ("E8", "D8"):
        gens, member = LATTICES[name]
        for _ in range(200):
            v = rnd_point(rng, gens)
            check(onorm(v) % 2 == 0, "%s not even at %s" % (name, v))
    gens, _ = LATTICES["D8*"]
    odd = [v for v in (rnd_point(rng, gens) for _ in range(200)) if onorm(v) % 2 == 1]
    check(odd, "D8* unexpectedly even")
    print("     E8, D8 even (200 random points each); D8* has odd-norm points: yes")
    # index [D8* : E8] = 2: E8 subset D8*, proper, and 2*D8* subset E8
    gE, mE = LATTICES["E8"]
    gS, mS = LATTICES["D8*"]
    check(all(mS(g) for g in gE), "E8 not subset of D8*")
    check(not mE(E[0]) and mS(E[0]), "index argument broken (e0)")
    check(all(mE(scale(2, g)) for g in gS), "2*D8* not subset of E8")
    print("     [D8* : E8] = 2 verified by membership (E8 proper in D8*, 2*D8* in E8)")
    # Gram determinants of bases
    d8basis = D8_GENS
    d8sbasis = E[:7] + [SVEC]
    # E8 basis: 2s = (e0+e1)+(e2+e3)+(e4+e5)+(e6+e7) = g0+g2+g4+g6, so replacing g0 by s
    # scales covolume by 1/2: covol(D8)=2 -> covol(E8)=1 (Gram det 1)
    e8basis = [SVEC] + D8_GENS[1:]
    print("     Gram det: D8 basis = %s (expect 4), D8* basis = %s (expect 1/4), E8 basis = %s (expect 1)"
          % (gram_det(d8basis), gram_det(d8sbasis), gram_det(e8basis)))
    check(gram_det(d8basis) == 4, "D8 Gram det != 4")
    check(gram_det(d8sbasis) == Fraction(1, 4), "D8* Gram det != 1/4")
    check(gram_det(e8basis) == 1, "E8 Gram det != 1")


def test_B_integrality():
    rng = random.Random(20260102)
    for name, (gens, member) in LATTICES.items():
        for _ in range(200):
            X = rnd_j3(rng, gens)
            check(norm(X).denominator == 1, "%s: det not integral at %s" % (name, X[:3]))
        # N vanishes on the 27 standard basis vectors (diagonal units + single-slot gen elements)
        basis27 = [mk((1, 0, 0)), mk((0, 1, 0)), mk((0, 0, 1))]
        for s in range(3):
            for g in gens:
                x = [None, None, None]
                x[s] = g
                basis27.append(mk((0, 0, 0), x[0], x[1], x[2]))
        bad = [b for b in basis27 if norm(b) != 0]
        check(not bad, "%s: N nonzero on a standard basis vector" % name)
        print("     %s: det integral on 200 random J3 points; N = 0 on all %d standard basis vectors"
              % (name, len(basis27)))


def test_C_mod23():
    rng = random.Random(20260103)
    # diagonal witness pair: B(diag(1,1,0), diag(0,0,1)) = 1  =>  kappa = 0 mod 6 necessary
    D1 = mk((1, 1, 0))
    D2 = mk((0, 0, 1))
    B = norm(add(D1, D2)) - norm(D1) - norm(D2)
    check(B == 1, "diagonal witness B != 1")
    print("     diagonal witness: B(diag(1,1,0),diag(0,0,1)) = %s => admissible kappa subset 6Z on any lattice with standard diagonal" % B)
    for name, (gens, member) in LATTICES.items():
        # mod-2 and mod-3 non-additivity witnesses involving slots (random search)
        w2 = w3 = None
        for _ in range(4000):
            X = rnd_j3(rng, gens, 1)
            Y = rnd_j3(rng, gens, 1)
            b = norm(add(X, Y)) - norm(X) - norm(Y)
            if w2 is None and b % 2 == 1:
                w2 = (X, Y, b)
            if w3 is None and b % 3 != 0:
                w3 = (X, Y, b)
            if w2 and w3:
                break
        check(w2 is not None, "%s: no mod-2 non-additivity witness found" % name)
        check(w3 is not None, "%s: no mod-3 non-additivity witness found" % name)
        print("     %s: mod-2 witness B%%2=%s, mod-3 witness B%%3=%s (N mod 2 and mod 3 both non-linear)"
              % (name, w2[2] % 2, w3[2] % 3))
    # D8 one-monomial claim: N = d1 d2 d3 (mod 2) on J3(D8)
    gens, _ = LATTICES["D8"]
    for _ in range(300):
        X = rnd_j3(rng, gens)
        d = X[0:3]
        check(norm(X) % 2 == (d[0] * d[1] * d[2]) % 2, "D8 mod-2 one-monomial claim fails")
    print("     D8: N == d1*d2*d3 (mod 2) on 300 random points (one-monomial claim CONFIRMED)")
    # E8 two-monomial claim: N mod 2 is NOT d1d2d3 alone (a slot-triple term exists)
    gens, _ = LATTICES["E8"]
    found = None
    for _ in range(4000):
        X = rnd_j3(rng, gens, 1)
        d = X[0:3]
        if norm(X) % 2 != (d[0] * d[1] * d[2]) % 2:
            found = X
            break
    check(found is not None, "E8: no second mod-2 monomial found")
    print("     E8: found X with N(X) %% 2 != d1d2d3 %% 2 (second slot-triple monomial exists): d=%s" % (found[0:3],))


def test_D_kappa():
    rng = random.Random(20260104)
    D1 = mk((1, 1, 0))
    D2 = mk((0, 0, 1))
    for name, (gens, member) in LATTICES.items():
        admissible = []
        for kappa in range(1, 25):
            ok = True
            # deterministic diagonal pair first
            if (2 * kappa * 1) % 12 != 0:
                ok = False
            if ok:
                for _ in range(300):
                    X = rnd_j3(rng, gens, 1)
                    Y = rnd_j3(rng, gens, 1)
                    lhs = (2 * kappa * norm(add(X, Y))) % 12
                    rhs = ((2 * kappa * norm(X)) + (2 * kappa * norm(Y))) % 12
                    if lhs != rhs:
                        ok = False
                        break
            if ok:
                # phi_kappa must vanish identically for kappa in 6Z (2*kappa = 0 mod 12)
                for _ in range(100):
                    X = rnd_j3(rng, gens, 1)
                    if (2 * kappa * norm(X)) % 12 != 0:
                        ok = False
                        break
            if ok:
                admissible.append(kappa)
        print("     %s: admissible kappa in 1..24 (direct sampling) = %s" % (name, admissible))
        check(admissible == [6, 12, 18, 24], "%s: admissible kappa != {6,12,18,24}" % name)


def test_E_dictionary_arc():
    rng = random.Random(20260105)
    D1 = mk((1, 0, 0))
    D2 = mk((0, 1, 0))
    D3 = mk((0, 0, 1))
    w = mk((0, 0, 0), None, None, E[0])  # slot_3(1) = x_(0,1) = real 1
    # rank dictionary witnesses
    check(sharp(D1) == [Fraction(0)] * 27 and sharp(D2) == [Fraction(0)] * 27
          and sharp(D3) == [Fraction(0)] * 27, "rank-1 idempotents have nonzero sharp")
    check(cross(D1, D2) == D3, "D1 x D2 != D3")
    X = mk((1, 1, 0), None, None, E[0])  # [[1,1,0],[1,1,0],[0,0,0]]
    check(sharp(X) == [Fraction(0)] * 27 and norm(X) == 0, "rank-1 non-idempotent witness fails")
    Y = add(D1, D2)
    check(norm(Y) == 0 and sharp(Y) == D3, "rank-2 witness Y = D1+D2 fails")
    # D^2 (cup square) = X x X = 2 X^#  and D^3 = cup3 = 6N
    for _ in range(60):
        Xr = mk([Fraction(rng.randint(-2, 2)) for _ in range(3)],
                [Fraction(rng.randint(-2, 2)) for _ in range(8)],
                [Fraction(rng.randint(-2, 2)) for _ in range(8)],
                [Fraction(rng.randint(-2, 2)) for _ in range(8)])
        check(cross(Xr, Xr) == scale(2, sharp(Xr)), "X x X != 2X^#")
        check(cup3(Xr, Xr, Xr) == 6 * norm(Xr), "cup3 != 6N")
    print("     dictionary: D_i^#=0, D1xD2=D3, rank-1 non-idempotent X^#=0, Y=D1+D2 rank-2 (Y^#=D3);")
    print("     cup square X x X = 2X^# and cup3(X,X,X) = 6N on 60 random elements")
    # arc identities
    check(cross(D1, w) == [Fraction(0)] * 27 and cross(D2, w) == [Fraction(0)] * 27, "f_i x w != 0")
    check(cross(w, w) == scale(-2, D3), "w x w != -2 D3")
    for m in range(0, 7):
        fm = add(add(D1, scale(m, w)), scale(m * m, D2))
        check(sharp(fm) == [Fraction(0)] * 27, "f(%d)^# != 0" % m)
        check(norm(fm) == 0, "det f(%d) != 0" % m)
        check(tr(fm) == 1 + m * m, "tr f(%d) != 1+m^2" % m)
    print("     arc: f1 x w = f2 x w = 0, w x w = -2 D3, f(m)^# = 0, det f(m) = 0, tr f(m) = 1+m^2 (m=0..6)")
    # quadric cone identity X(a,m,b)^# = (ab - m^2) D3
    def Xamb(a, m, b):
        return add(add(scale(a, D1), scale(m, w)), scale(b, D2))
    for a in range(-2, 3):
        for m in range(-2, 3):
            for b in range(-2, 3):
                check(sharp(Xamb(a, m, b)) == scale(a * b - m * m, D3),
                      "quadric identity fails at (%d,%d,%d)" % (a, m, b))
    for _ in range(200):
        a = Fraction(rng.randint(-3, 3), rng.randint(1, 3))
        m = Fraction(rng.randint(-3, 3), rng.randint(1, 3))
        b = Fraction(rng.randint(-3, 3), rng.randint(1, 3))
        check(sharp(Xamb(a, m, b)) == scale(a * b - m * m, D3), "quadric identity fails at random point")
    print("     quadric cone: X(a,m,b)^# = (ab - m^2) D3 on 125-point grid + 200 random rational points")


def test_F_reorder():
    # slot triple (e1, e2, e3): correct order (x0 x1) x2 gives Re = -1; swapped (x0 x2) x1 gives +1
    X = mk((0, 0, 0), E[1], E[2], E[3])
    n_correct = norm(X)
    d, x = X[0:3], [X[3:11], X[11:19], X[19:27]]
    n_swapped = d[0] * d[1] * d[2] - sum(d[i] * odot(x[i], x[i]) for i in range(3)) \
        + 2 * omul(omul(x[0], x[2]), x[1])[0]
    c3 = cup3(X, X, X)
    check(n_correct == -2, "norm with (x0x1)x2 order != -2 (got %s)" % n_correct)
    check(n_swapped == 2, "swapped order != +2 (got %s)" % n_swapped)
    check(c3 == 6 * n_correct, "cup3 != 6N for correct order")
    check(c3 != 6 * n_swapped, "swapped order accidentally satisfies cup3 = 6N")
    print("     Re-term order: N = %s with (x1x2)x3 order; swapped order gives %s; cup3(X,X,X) = %s = 6N only for the correct order"
          % (n_correct, n_swapped, c3))


def test_G_gram():
    gens, _ = LATTICES["D8*"]
    slot_basis = E[:7] + [SVEC]
    basis27 = [mk((1, 0, 0)), mk((0, 1, 0)), mk((0, 0, 1))]
    for s in range(3):
        for g in slot_basis:
            x = [None, None, None]
            x[s] = g
            basis27.append(mk((0, 0, 0), x[0], x[1], x[2]))
    check(len(basis27) == 27, "basis27 wrong size")
    G = [[T_direct(basis27[i], basis27[j]) for j in range(27)] for i in range(27)]
    d = det_q(G)
    check(d == 2 ** 18, "trace-form Gram det on J3(D8*) = %s != 2^18" % d)
    print("     trace-form Gram det on J3(D8*) = %s = 2^18 (claim CONFIRMED); T nondegenerate" % d)


def test_H_j3Z():
    rng = random.Random(20260106)
    # J3(Z): real slots only (x_i in Z*e0)
    def rnd_j3z():
        d = [Fraction(rng.randint(-2, 2)) for _ in range(3)]
        return mk(d, scale(rng.randint(-2, 2), E[0]), scale(rng.randint(-2, 2), E[0]),
                  scale(rng.randint(-2, 2), E[0]))
    D1 = mk((1, 1, 0))
    D2 = mk((0, 0, 1))
    admissible = []
    for kappa in range(1, 13):
        ok = (2 * kappa) % 12 == 0
        if ok:
            for _ in range(200):
                X, Y = rnd_j3z(), rnd_j3z()
                if (2 * kappa * norm(add(X, Y))) % 12 != ((2 * kappa * norm(X)) + (2 * kappa * norm(Y))) % 12:
                    ok = False
                    break
        if ok:
            admissible.append(kappa)
    check(admissible == [6, 12], "J3(Z) admissible kappa in 1..12 = %s != [6,12]" % admissible)
    # c2 = 0 admissible for kappa = 6: chi = kappa*N/6 = N integral
    for _ in range(200):
        X = rnd_j3z()
        check((6 * norm(X)) % 6 == 0 and norm(X).denominator == 1, "J3(Z) c2=0 RR fails")
    print("     J3(Z) rank-6 sanity: admissible kappa in 1..12 = %s; c2 = 0 RR-admissible at kappa = 6 (E^3 model)" % admissible)


def main():
    tests = [("A lattices", test_A_lattices), ("B integrality", test_B_integrality),
             ("C mod2/mod3", test_C_mod23), ("D kappa", test_D_kappa),
             ("E dictionary/arc", test_E_dictionary_arc), ("F Re-order", test_F_reorder),
             ("G Gram 2^18", test_G_gram), ("H J3(Z) sanity", test_H_j3Z)]
    failures = []
    for name, fn in tests:
        try:
            fn()
            print("ok   " + name)
        except Exception as err:
            failures.append(name)
            print("FAIL " + name + ": " + str(err))
    if failures:
        raise ValueError("VECTOR2 ATTACK: failures in %s" % failures)
    print("VECTOR2 ATTACK PASS: all independently re-verified claims confirmed.")


if __name__ == "__main__":
    main()
