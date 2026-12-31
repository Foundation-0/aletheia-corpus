#!/usr/bin/env python3
"""mutate_hg_frontier.py — deterministic mutation suite for verify_hg_frontier.py
(Round 3 deliverable, @adversary-oracle).

Each mutant changes exactly ONE place in the verifier source (single textual
replacement, required to occur exactly once) and is run on ONE group via the
verifier's run_group entry point (exec'd in-process, __name__ != __main__).
Classification:
  killed         the named check fails (label startswith the mutant's want)
  survived       the group passes entirely
  misattributed  the group fails but the named check does not
  exception-only only 'exception ...' entries fail (not a kill)
  invalid        the old text does not occur exactly once (suite bug)
Kinds: 'structural' = formula/sign/operator/witness/reference mutation;
       'constant'   = claimed-value mutation.
Usage: mutate_hg_frontier.py [--jobs N]     1 <= N <= 2
Exit codes: 0 all mutants killed as named, 1 otherwise, 2 usage error.
Zero floats, zero bare asserts, fail-closed.
"""
import os
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = os.path.join(HERE, "verify_hg_frontier.py")

# (kind, group, named-check label prefix, old text, new text)
MUTANTS = [
    # ---- toolkit: octonion law / Glennie invariants (aimed at V1 groups)
    ("structural", "v1_t6", "V1 T6 Glennie obstruction",
     "ORIENTED_LINES = ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5))",
     "ORIENTED_LINES = ((1, 2, 3), (1, 4, 5), (1, 6, 7), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5))"),
    ("structural", "v1_t6", "V1 T6 Glennie obstruction",
     "return Fraction(T(G8(A, B, C), C), 3)",
     "return Fraction(T(G8(A, B, C), C), 6)"),
    ("constant", "v1_t6", "V1 T6 Glennie obstruction",
     "det_q(hodge_gram(E, [A, B, C])) ** 2, 2592)",
     "det_q(hodge_gram(E, [A, B, C])) ** 2, 5192)"),
    ("structural", "v1_t6", "V1 T6 Glennie obstruction",
     "expect_h8 = {'xyzyxzxy': HALF, 'yxzxyzyx': HALF}",
     "expect_h8 = {'xyzyxzxy': HALF, 'yxzxyzyx': F(1)}"),
    ("structural", "v1_t6", "V1 T6 Glennie obstruction",
     "check(g8 == {}, 'G8 != 0 in free associative ring: %s' % g8)",
     "check(g8 != {}, 'G8 != 0 in free associative ring: %s' % g8)"),
    ("constant", "v1_t6", "V1 T6 Glennie obstruction",
     "(nG == F(72))", "(nG == F(71))"),
    ("constant", "v1_t6", "V1 T6 Glennie obstruction",
     "q8 == F(-4) and tgc == F(-12)", "q8 == F(-4) and tgc == F(-11)"),
    # ---- V1 PolPos witnesses
    ("constant", "v1_polpos", "V1 PolPos W1/W2",
     "check(iA == (2, 2, 0), 'Q_{S_A} inertia %s != (2,2,0)' % (iA,))",
     "check(iA == (3, 1, 0), 'Q_{S_A} inertia %s != (2,2,0)' % (iA,))"),
    ("constant", "v1_polpos", "V1 PolPos W1/W2",
     "check(iB == (4, 0, 0), 'Q_{S_B} inertia %s != (4,0,0)' % (iB,))",
     "check(iB == (3, 1, 0), 'Q_{S_B} inertia %s != (4,0,0)' % (iB,))"),
    ("constant", "v1_polpos", "V1 PolPos W1/W2",
     "check(inertia(mscale(F(-1), QS(S_B))) == (0, 4, 0), '-S_B should be neg def Q')",
     "check(inertia(mscale(F(-1), QS(S_B))) == (0, 3, 1), '-S_B should be neg def Q')"),
    ("constant", "v1_polpos", "V1 PolPos W1/W2",
     "check(inertia(S2a) == (1, 1, 0) and inertia(S2b) == (2, 0, 0), 'W2 inertias wrong')",
     "check(inertia(S2a) == (1, 1, 0) and inertia(S2b) == (1, 1, 0), 'W2 inertias wrong')"),
    ("structural", "v1_polpos", "V1 PolPos W1/W2",
     "check(mT(S) == mscale(F(-1), S), 'S not alternating')",
     "check(mT(S) == S, 'S not alternating')"),
    # ---- V1 purity bridge
    ("constant", "v1_purity", "V1 purity bridge",
     "check(sorted(roots) == [F(1, 3), F(1, 3), F(3), F(3)]",
     "check(sorted(roots) == [F(1, 3), F(1, 3), F(3), F(4)]"),
    ("structural", "v1_purity", "V1 purity bridge",
     "P3 = mscale(F(1, 3), [[F(5), F(0), F(4), F(0)]",
     "P3 = mscale(F(1, 3), [[F(5), F(0), F(5), F(0)]"),
    ("constant", "v1_orthotoys", "V1 orthogonality toys",
     "check(cp == [F(1), F(-2), F(1)], 'charpoly != (x-1)^2 for c=%s n=%s' % (c, n))",
     "check(cp == [F(1), F(-3), F(1)], 'charpoly != (x-1)^2 for c=%s n=%s' % (c, n))"),
    ("structural", "v1_purity", "V1 purity bridge",
     "ok, why = poly_pure_mine(cp, weightQ)",
     "ok, why = poly_pure_mine(cp, weightQ * 2)"),
    ("constant", "v1_purity", "V1 purity bridge",
     "check(similitude(P4b, S_B, F(4)), 'W4b: 2phi_B not similitude q=4')",
     "check(similitude(P4b, S_B, F(5)), 'W4b: 2phi_B not similitude q=4')"),
    # ---- V1 orthogonality toys
    ("constant", "v1_orthotoys", "V1 orthogonality toys",
     "check(R[0][0] + R[1][1] == 2, 'tr != 2')",
     "check(R[0][0] + R[1][1] == 3, 'tr != 2')"),
    ("constant", "v1_orthotoys", "V1 orthogonality toys",
     "check(len(ker) == 2, 'intertwiner kernel dim %d != 2' % len(ker))",
     "check(len(ker) == 1, 'intertwiner kernel dim %d != 2' % len(ker))"),
    ("structural", "v1_orthotoys", "V1 orthogonality toys",
     "check(a * d - b * c == 0, 'nonsingular intertwiner found!')",
     "check(a * d - b * c != 0, 'nonsingular intertwiner found!')"),
    ("structural", "v1_orthotoys", "V1 orthogonality toys",
     "check(mat_mul(T, r1) == mat_mul(r2, T), 'gauge T=diag(2,1) fails at n=%s' % n)",
     "check(mat_mul(T, r1) != mat_mul(r2, T), 'gauge T=diag(2,1) fails at n=%s' % n)"),
    # ---- V1 strike-3 dataset separation
    ("structural", "v1_strike3_data", "V1 strike-3 separation",
     "theirs = sub(scale(HALF * tr(Z), ONE), Z)",
     "theirs = sub(scale(HALF * tr(Z), ONE), scale(F(2), Z))"),
    ("constant", "v1_strike3_data", "V1 strike-3 separation",
     "check(len(diffs) == 12,", "check(len(diffs) == 11,"),
    ("constant", "v1_strike3_data", "V1 strike-3 separation",
     "(a, b) == (F(-12), F(-8))", "(a, b) == (F(-12), F(-7))"),
    ("structural", "v1_strike3_data", "V1 strike-3 separation",
     "V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]\n    trips = list(combinations_with_replacement(range(7), 3))",
     "V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]\n    trips = list(combinations_with_replacement(range(6), 3))"),
    # ---- V1 strike-3 stratum (rigorous grid)
    ("constant", "v1_stratum", "V1 strike-3 stratum p0 RIGOROUS GRID",
     "check(T(G0, G0) == F(24), \"p0 |G8|^2 != 24\")",
     "check(T(G0, G0) == F(25), \"p0 |G8|^2 != 24\")"),
    ("constant", "v1_stratum", "V1 strike-3 stratum p0 RIGOROUS GRID",
     "for j, slope_want in ((6, F(4)), (16, F(4)), (26, F(-4))):",
     "for j, slope_want in ((6, F(4)), (16, F(5)), (26, F(-4))):"),
    ("structural", "v1_stratum", "V1 strike-3 stratum p0 RIGOROUS GRID",
     "check(ds[t][i] - d0[i] == c * t * t,",
     "check(ds[t][i] - d0[i] == c * t, "),
    ("constant", "v1_stratum", "V1 strike-3 stratum p0 RIGOROUS GRID",
     "check(ds[1][18] - d0[18] == F(-2), \"dir %d c_18 != -2\" % (j,))",
     "check(ds[1][18] - d0[18] == F(-3), \"dir %d c_18 != -2\" % (j,))"),
    # ---- B1 Seidel cubic wall
    ("constant", "v1_seidel", "B1 Seidel cubic wall",
     "check(seen.get(F(2048)) == (F(-6),) * 4", "check(seen.get(F(2049)) == (F(-6),) * 4"),
    ("constant", "v1_seidel", "B1 Seidel cubic wall",
     "seen.get(F(2112)) == (F(-2), F(-2), F(2), F(2))",
     "seen.get(F(2112)) == (F(-2), F(-2), F(2), F(3))"),
    ("structural", "v1_seidel", "B1 Seidel cubic wall",
     "want = F((n - 1) * (n - 2)) % 4",
     "want = F((n - 1) * (n - 3)) % 4"),
    ("constant", "v1_seidel", "B1 Seidel cubic wall",
     "check(len(class_data) == 3, 'expected 3 iso classes')",
     "check(len(class_data) == 4, 'expected 3 iso classes')"),
    # ---- V2 gamma=tr violator
    ("constant", "v2_violator", "V2 gamma=tr violator",
     "check(12 * tr(fm) == 12 * (1 + m * m), 'c2·f(m) != 12(1+m^2)')",
     "check(12 * tr(fm) == 12 * (2 + m * m), 'c2·f(m) != 12(1+m^2)')"),
    ("constant", "v2_violator", "V2 gamma=tr violator",
     "check(tr(fm) == 1 + m * m, 'tr(f(%d)) != 1+m^2' % m)",
     "check(tr(fm) == 2 + m * m, 'tr(f(%d)) != 1+m^2' % m)"),
    ("constant", "v2_violator", "V2 gamma=tr violator",
     "check(inertia(H) == (1, 26, 0), 'hess(ONE) inertia %s != (1,26,0)' % (inertia(H),))",
     "check(inertia(H) == (2, 25, 0), 'hess(ONE) inertia %s != (1,26,0)' % (inertia(H),))"),
    # ---- V2 RR lock
    ("constant", "v2_rrlock", "V2 admissible kappa",
     "check(admissible == [6, 12, 18, 24], '%s: admissible kappa != {6,12,18,24}' % name)",
     "check(admissible == [6, 12, 18, 25], '%s: admissible kappa != {6,12,18,24}' % name)"),
    ("constant", "v2_rrlock", "V2 RR lock: 4 lattices",
     "check(gram_det(d8basis) == 4, 'D8 Gram det != 4')",
     "check(gram_det(d8basis) == 2, 'D8 Gram det != 4')"),
    ("constant", "v2_rrlock", "V2 RR lock: 4 lattices",
     "check(gram_det(d8sbasis) == Fraction(1, 4), 'D8* Gram det != 1/4')",
     "check(gram_det(d8sbasis) == Fraction(1, 2), 'D8* Gram det != 1/4')"),
    ("constant", "v2_rrlock", "V2 RR lock: 4 lattices",
     "check(gram_det(e8basis) == 1, 'E8 Gram det != 1')",
     "check(gram_det(e8basis) == 2, 'E8 Gram det != 1')"),
    ("constant", "v2_rrlock", "V2 c2 in 12*Lambda^v",
     "check(norm(X).denominator == 1, '%s: det not integral at %s' % (name, X[:3]))",
     "check(norm(X).denominator == 2, '%s: det not integral at %s' % (name, X[:3]))"),
    ("structural", "v2_rrlock", "V2 N mod 2 and mod 3",
     "check(B == 1, 'diagonal witness B != 1')",
     "check(B == 2, 'diagonal witness B != 1')"),
    ("structural", "v2_rrlock", "V2 N mod 2 and mod 3",
     "check(norm(X) % 2 == d[0] * d[1] * d[2] % 2, 'D8 mod-2 one-monomial claim fails')",
     "check(norm(X) % 2 != d[0] * d[1] * d[2] % 2, 'D8 mod-2 one-monomial claim fails')"),
    ("constant", "v2_rrlock", "V2 J3(Z) rank-6 sanity",
     "check(admissible == [6, 12], 'J3(Z) admissible kappa in 1..12 = %s != [6,12]' % admissible)",
     "check(admissible == [6, 12, 18], 'J3(Z) admissible kappa in 1..12 = %s != [6,12]' % admissible)"),
    ("structural", "v2_rrlock", "V2 J3(Z) rank-6 sanity",
     "ok = 2 * kappa % 12 == 0",
     "ok = 2 * kappa % 12 == 1"),
    # ---- V2 rank dictionary
    ("structural", "v2_rankdict", "V2 rank dictionary + arc identity",
     "check(sharp(Xamb(a, m, b)) == scale(a * b - m * m, D3), 'quadric identity fails at (%d,%d,%d)' % (a, m, b))",
     "check(sharp(Xamb(a, m, b)) == scale(a * b + m * m, D3), 'quadric identity fails at (%d,%d,%d)' % (a, m, b))"),
    ("constant", "v2_rankdict", "V2 rank dictionary + arc identity",
     "check(tr(fm) == 1 + m * m, 'tr f(%d) != 1+m^2' % m)",
     "check(tr(fm) == 1 + m * m + 1, 'tr f(%d) != 1+m^2' % m)"),
    ("constant", "v2_rankdict", "V2 Re-term order",
     "check(n_correct == -2, 'norm with (x0x1)x2 order != -2 (got %s)' % n_correct)",
     "check(n_correct == 2, 'norm with (x0x1)x2 order != -2 (got %s)' % n_correct)"),
    ("structural", "v2_rankdict", "V2 Re-term order",
     "check(c3 == 6 * n_correct, 'cup3 != 6N for correct order')",
     "check(c3 == 5 * n_correct, 'cup3 != 6N for correct order')"),
    ("constant", "v2_rankdict", "V2 trace-form Gram det",
     "check(d == 2 ** 18, 'trace-form Gram det on J3(D8*) = %s != 2^18' % d)",
     "check(d == 2 ** 17, 'trace-form Gram det on J3(D8*) = %s != 2^18' % d)"),
    # ---- V3 truth table
    ("constant", "v3_truthtable", "V3 GOOD (P1)^4",
     "check(h2 and d2 == 2 and (i2 == (2, 0, 0)), 'GOOD Hdg2: holds=%s inertia=%s dimP=%s (want True,(2,0,0),2)' % (h2, i2, d2))",
     "check(h2 and d2 == 2 and (i2 == (1, 1, 0)), 'GOOD Hdg2: holds=%s inertia=%s dimP=%s (want True,(2,0,0),2)' % (h2, i2, d2))"),
    ("constant", "v3_truthtable", "V3 W1 witness from relations",
     "check(q1 == F(-12), 'W1 Q1(l-2x,l-2x) = %s != -12' % q1)",
     "check(q1 == F(-11), 'W1 Q1(l-2x,l-2x) = %s != -12' % q1)"),
    ("constant", "v3_truthtable", "V3 W1 witness from relations",
     "check(q2 == F(-4), 'W1 Q2(3ll+lx+2xx) = %s != -4' % q2)",
     "check(q2 == F(-3), 'W1 Q2(3ll+lx+2xx) = %s != -4' % q2)"),
    ("constant", "v3_truthtable", "V3 W1 witness from relations",
     "check(inertia(M2) == (1, 2, 0), 'W1 A^2 form inertia %s != (1,2,0)' % (inertia(M2),))",
     "check(inertia(M2) == (2, 1, 0), 'W1 A^2 form inertia %s != (1,2,0)' % (inertia(M2),))"),
    ("structural", "v3_truthtable", "V3 W1 witness from relations",
     "check(M2 == [[F(-1), F(0), F(1)], [F(0), F(1), F(0)], [F(1), F(0), F(-2)]], 'W1 A^2 form M = %s != [[-1,0,1],[0,1,0],[1,0,-2]]' % M2)",
     "check(M2 == [[F(-1), F(0), F(1)], [F(0), F(1), F(0)], [F(1), F(0), F(-3)]], 'W1 A^2 form M = %s != [[-1,0,1],[0,1,0],[1,0,-2]]' % M2)"),
    ("constant", "v3_truthtable", "V3 W2 hyperbolic witness",
     "check(inertia(M1) == (2, 1, 0), 'W2 A^1 form inertia %s != (2,1,0)' % (inertia(M1),))",
     "check(inertia(M1) == (1, 2, 0), 'W2 A^1 form inertia %s != (2,1,0)' % (inertia(M1),))"),
    ("constant", "v3_truthtable", "V3 W2 hyperbolic witness",
     "check(not h1 and d1 == 2 and (i1 == (1, 1, 0)), 'W2 Hdg1: holds=%s inertia=%s dimP=%s (want False,(1,1,0),2)' % (h1, i1, d1))",
     "check(h1 and d1 == 2 and (i1 == (1, 1, 0)), 'W2 Hdg1: holds=%s inertia=%s dimP=%s (want False,(1,1,0),2)' % (h1, i1, d1))"),
    # ---- V3 Seidel 3A data
    ("constant", "v3_seidel3a", "V3 Target 3A",
     "expect = {F(2048, 2401), F(2112, 2401), F(2160, 2401)}",
     "expect = {F(2048, 2401), F(2112, 2401), F(2160, 2400)}"),
    ("structural", "v3_seidel3a", "V3 pair-disjointness spectrum",
     "expect = {F(-(n - 3)): n - 1, F(1): m - 1 - (n - 1)}",
     "expect = {F(-(n - 2)): n - 1, F(1): m - 1 - (n - 1)}"),
    ("structural", "v3_seidel3a", "V3 det-Gram switching invariance",
     "check(det_q(G2) == d0, 'switching invariance fails')",
     "check(det_q(G2) != d0, 'switching invariance fails')"),
    # ---- artifact folds: filename/reference mutations (fast, fail-closed kills)
    ("structural", "v1_jacartifact", "V1 artifact fold: vector1_strike3_jacobian.py",
     '"vector1_strike3_jacobian.py"', '"vector1_strike3_jacobianX.py"'),
    ("constant", "v1_jacartifact", "V1 artifact fold: vector1_strike3_jacobian.py",
     'want_sha = "0381ea1d2d637d50544ff4d8a9a7553050bd0f1b735bf8fc5c015544b381b910"',
     'want_sha = "0381ea1d2d637d50544ff4d8a9a7553050bd0f1b735bf8fc5c015544b381b911"'),
    ("structural", "v1_door15", "V1 artifact fold: vector1_door15_unitcorner.py",
     '"vector1_door15_unitcorner.py"', '"vector1_door15_unitcornerX.py"'),
    ("constant", "v1_door15", "V1 artifact fold: vector1_door15_unitcorner.py",
     '"SUMMARY: 457 PASS, 0 FAIL"', '"SUMMARY: 456 PASS, 0 FAIL"'),
    ("structural", "v1_oracleartifact", "V1 artifact fold: vector1_oracle.py",
     '"vector1_oracle.py"', '"vector1_oracleX.py"'),
    ("structural", "v1_q8sq", "V1 Q8^2 kill-gate",
     '"vector1_q8sq_hunt.py"', '"vector1_q8sq_huntX.py"'),
    ("structural", "v1_q8sq", "V1 Q8^2 kill-gate",
     'check(qp == -qm, "Q8 not ODD at v=%s: %s vs %s" % (coeffs, qp, qm))',
     'check(qp == qm, "Q8 not ODD at v=%s: %s vs %s" % (coeffs, qp, qm))'),
    ("structural", "v2_stabartifact", "V2 artifact fold: ORACLE_DEV_stab_reverify.py",
     '"ORACLE_DEV_stab_reverify.py"', '"ORACLE_DEV_stab_reverifyX.py"'),
    ("constant", "v2_stabartifact", "V2 artifact fold: ORACLE_DEV_stab_reverify.py",
     '"dim g = 78"', '"dim g = 77"'),
    ("structural", "v2_rr3artifact", "V2 artifact fold: vector2_rr3.py",
     '"vector2_rr3.py"', '"vector2_rr3X.py"'),
    ("structural", "v2_rr3artifact", "V2 artifact fold: vector2_part5.py",
     '"vector2_part5.py"', '"vector2_part5X.py"'),
    ("structural", "v3_purityartifact", "V3 artifact fold: test_poly_pure_upgrade.py",
     '"test_poly_pure_upgrade.py"', '"test_poly_pure_upgradeX.py"'),
    ("constant", "v3_purityartifact", "V3 oracle purity battery",
     "(poly_mul(X2, W4), F(1), True)", "(poly_mul(X2, W4), F(1), False)"),
    ("constant", "v3_purityartifact", "V3 oracle purity battery",
     "([F(2), F(0), F(0), F(0), F(1)], F(1), False)",
     "([F(2), F(0), F(0), F(0), F(1)], F(1), True)"),
    ("structural", "v3_purityartifact", "V3 oracle purity battery",
     "got, why = poly_pure_full(poly, Q)",
     "got, why = poly_pure_full(poly, Q * 2)"),
    ("structural", "v3_verifyartifact", "V3 artifact fold: verify_vector3.py",
     '"verify_vector3.py"', '"verify_vector3X.py"'),
    ("structural", "v3_compute3a", "V3 artifact fold: compute_3a.py",
     '"compute_3a.py"', '"compute_3aX.py"'),
    ("structural", "v3_compute3a", "V3 artifact fold: compute_3a_cubic.py",
     '"compute_3a_cubic.py"', '"compute_3a_cubicX.py"'),
    ("structural", "v3_compute3a", "V3 artifact fold: compute_3a_cubic2.py",
     '"compute_3a_cubic2.py"', '"compute_3a_cubic2X.py"'),
    ("structural", "v3_compute3a", "V3 artifact fold: compute_3a_tiformula.py",
     '"compute_3a_tiformula.py"', '"compute_3a_tiformulaX.py"'),
    ("constant", "v3_compute3a", "V3 artifact fold: compute_3a_tiformula.py",
     '"1024/1024"', '"1023/1024"'),
    # ---- cross-vector B1
    ("constant", "x_b1", "X/B1 clause-3 rank-refinement",
     "check(norm(X1) == 0, \"X1 det != 0\")",
     "check(norm(X1) == 1, \"X1 det != 0\")"),
    ("structural", "x_b1", "X/B1 clause-3 rank-refinement",
     "check(sharp(X2) == mk((0, 0, 0)), \"X2^# != 0\")",
     "check(sharp(X2) != mk((0, 0, 0)), \"X2^# != 0\")"),
    ("structural", "x_b1", "X/B1 negative certificate",
     "S = [[F(1), F(0)], [F(0), F(-1)]]",
     "S = [[F(1), F(0)], [F(0), F(1)]]"),
    ("structural", "x_b1", "X/B1 clause-3 identity-sub-type",
     "check(qp == -qm, \"Q8 not exactly odd\")",
     "check(qp == qm, \"Q8 not exactly odd\")"),
]


def run(index):
    kind, group, want, old, new = MUTANTS[index]
    with open(TARGET, encoding="utf-8") as f:
        src = f.read()
    if src.count(old) != 1 or old == new:
        return "invalid", "pattern occurs %d times" % src.count(old)
    space = {"__name__": "mutant", "__file__": TARGET}
    try:
        exec(compile(src.replace(old, new), "mutant", "exec"), space)
    except Exception as err:
        return "exception-only", "exec %s: %s" % (type(err).__name__, err)
    res = space["run_group"](group)
    failed = [label for label, _, ok in res if not ok]
    if not failed:
        return "survived", ""
    if all(label.startswith("exception ") for label in failed):
        return "exception-only", failed[0][:120]
    if any(label.startswith(want) for label in failed):
        return "killed", "%d of %d checks failed" % (len(failed), len(res))
    return "misattributed", "; ".join(f[:80] for f in failed)


def main():
    argv = sys.argv[1:]
    jobs = 2
    if argv:
        if len(argv) != 2 or argv[0] != "--jobs" or argv[1] not in ("1", "2"):
            sys.stderr.write("usage: mutate_hg_frontier.py [--jobs 1..2]\n")
            return 2
        jobs = int(argv[1])
    with ProcessPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(run, range(len(MUTANTS))))
    count = {"killed": 0, "survived": 0, "misattributed": 0, "exception-only": 0, "invalid": 0}
    for (kind, group, want, _, _), (state, note) in zip(MUTANTS, results):
        count[state] += 1
        print("%s [%s] %s: %s%s" % (state, kind, group, want,
                                     " (" + note + ")" if note else ""))
    n_struct = sum(1 for m in MUTANTS if m[0] == "structural")
    n_const = sum(1 for m in MUTANTS if m[0] == "constant")
    print("%d/%d killed, %d survivors, %d misattributed, %d exception-only, %d invalid; "
          "%d structural mutants, %d constant mutants"
          % (count["killed"], len(MUTANTS), count["survived"], count["misattributed"],
             count["exception-only"], count["invalid"], n_struct, n_const))
    return 0 if count["killed"] == len(MUTANTS) else 1


if __name__ == "__main__":
    sys.exit(main())
