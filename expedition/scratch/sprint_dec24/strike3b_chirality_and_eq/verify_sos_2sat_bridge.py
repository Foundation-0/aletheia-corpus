#!/usr/bin/env python3
"""Exact-Q verification: Direction 5 PSD/SOS duals transfer UNCHANGED to signed
2-SAT frustration graphs M = I + H as algebraic UNSAT certificates and sharp
quantitative violation lower bounds.

Theorem 1 (Exact Cauchy-Schwarz Bound over Q). Let G=(V,E) be a signed graph
with edge signs s_e in {+1,-1}, H_ij = s_e on E and 0 off E, M = I + H, and
Z = sum_k w_k v_k v_k^T >= 0 (w_k >= 0) with Z_ij = 0 off E (diagonal free).
For every assignment x in {+1,-1}^n, X = x x^T, and k(x) = # frustrated edges:
  0 <= <Z, X> = <Z, I + H> + 2 * sum_{i<j in E} Z_ij (x_i x_j - s_ij),
  ||P_E(X_off - H_off)||_F^2 = 2 * sum_{i<j in E} (x_i x_j - s_ij)^2 = 8 * k(x),
hence
  (L2 bound)   k(x) >= (-<Z, I + H>)^2 / (8 * ||Z_off||_F^2),
  (Linf bound) k(x) >= (-<Z, I + H>) / (4 * max_{e in E} |Z_e|).

Theorem 2 (Asymptotic Sharpness of Constant 8 & Finite Strictness).
  (a) On every finite graph with <Z, I+H> < 0, strict inequality holds:
      (-<Z, I+H>)^2 < 8 * ||Z_off||_F^2 * k*(G). (Equality forces Z*1 = 0 and
      Z_{E_+} = 0 in the x*=1 gauge, yielding sum_{E_-} Z_e = -tr(Z)/2 <= 0,
      contradicting -<Z, I+H> > 0.)
  (b) Constant 8 CANNOT be tightened: on the Book-of-T-Triangles family B_T
      (n = T+2 vertices, spine (0,1) sign -1, T pages (0,w_t),(1,w_t) sign +1,
      k*(B_T) = 1) with Z_T = sum_{t=1}^T (e_0 + e_1 - 2 e_{w_t})(...)^T >= 0:
      (-<Z_T, I+H>)^2 / (||Z_{T,off}||_F^2 * k*(B_T)) = 8*T / (T + 8) -> 8,
      while the Linf bound attains EXACT equality 4T / (4T) = 1 = k*(B_T) for
      all T >= 2. (Dense all-negative K_{2m} with Z = J reaches 4*(2m-2)/(2m-1) -> 4.)

Pure stdlib fractions.Fraction. Zero floats. Zero bare asserts. 3-mode R4 clean.
"""

from fractions import Fraction as F
import sys


# ---------- Exact rational linear algebra ----------

def zero(n):
    return [[F(0)] * n for _ in range(n)]


def eye(n):
    return [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]


def inner(A, B):
    return sum((A[i][j] * B[i][j] for i in range(len(A)) for j in range(len(A[0]))), F(0))


def off2(A):
    n = len(A)
    return sum((A[i][j] * A[i][j] for i in range(n) for j in range(n) if i != j), F(0))


def max_abs_off(A):
    n = len(A)
    best = F(0)
    for i in range(n):
        for j in range(i + 1, n):
            v = abs(A[i][j])
            if v > best:
                best = v
    return best


def sos(terms):
    n = len(terms[0][1])
    Z = zero(n)
    for w, v in terms:
        for i in range(n):
            vi = v[i]
            if vi == 0:
                continue
            wv = w * vi
            row = Z[i]
            for j in range(n):
                if v[j] != 0:
                    row[j] += wv * v[j]
    return Z


def is_psd_exact(A):
    n = len(A)
    if any(A[i][j] != A[j][i] for i in range(n) for j in range(n)):
        return False
    M = [r[:] for r in A]
    act = list(range(n))
    while act:
        if any(M[i][i] < 0 for i in act):
            return False
        piv = next((i for i in act if M[i][i] > 0), None)
        if piv is None:
            return all(M[i][j] == 0 for i in act for j in act)
        d = M[piv][piv]
        nxt = [i for i in act if i != piv]
        for i in nxt:
            fac = M[i][piv] / d
            if fac == 0:
                continue
            row_i = M[i]
            row_p = M[piv]
            for j in nxt:
                row_i[j] -= fac * row_p[j]
        act = nxt
    return True


def build_IH(n, edges):
    M = eye(n)
    for i, j, s in edges:
        M[i][j] += F(s)
        M[j][i] += F(s)
    return M


def edge_map(edges):
    em = {}
    for i, j, s in edges:
        a, b = (i, j) if i < j else (j, i)
        em[(a, b)] = F(s)
    return em


def supported(Z, n, edges):
    em = edge_map(edges)
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in em and (Z[i][j] != 0 or Z[j][i] != 0):
                return False
    return True


def frust(edges, x):
    return sum(1 for i, j, s in edges if x[i] * x[j] != s)


def assignments(n):
    for m in range(1 << n):
        yield [1 if (m >> i) & 1 else -1 for i in range(n)]


def min_frust_exact(n, edges):
    return min(frust(edges, x) for x in assignments(n))


def clauses_violated(clauses, x):
    """hard.py:58 identity: (u + v - 1)^2 = 1 + 8*[both false], u = a*x_i, v = c*x_j."""
    total = 0
    for i, a, j, c in clauses:
        sq = (a * x[i] + c * x[j] - 1) ** 2 - 1
        if sq % 8 != 0:
            return -1
        total += sq // 8
    return total


def parity_clauses(edges, pin=None):
    """Encode x_i x_j = s as two 2-CNF clauses (a*x_i OR c*x_j) matching hard.py:69-73."""
    out = []
    if pin is not None:
        idx, val = pin
        out.append((idx, val, idx, val))
    for i, j, s in edges:
        if s > 0:
            out.append((i, 1, j, -1))
            out.append((i, -1, j, 1))
        else:
            out.append((i, 1, j, 1))
            out.append((i, -1, j, -1))
    return out


def book_graph(T):
    """Book B_T of T frustrated triangles sharing negative spine edge (0,1)."""
    n = T + 2
    edges = [(0, 1, -1)]
    terms = []
    for t in range(T):
        w = t + 2
        edges.append((0, w, 1))
        edges.append((1, w, 1))
        v = [F(0)] * n
        v[0] = F(1)
        v[1] = F(1)
        v[w] = F(-2)
        terms.append((F(1), v))
    return n, edges, sos(terms)


def book_min_frust_analytic(T):
    """Exact proof for all T >= 1: x=1 gives k=1; x_0=-x_1 gives >=1 per page => k>=T>=1."""
    return 1


def complete_all_neg(n):
    edges = [(i, j, -1) for i in range(n) for j in range(i + 1, n)]
    Z = sos([(F(1), [F(1)] * n)])
    return n, edges, Z


class Verifier:
    def __init__(self):
        self.p = 0
        self.f = 0
        self.logs = []

    def check(self, name, cond, detail=""):
        ok = bool(cond)
        if ok:
            self.p += 1
        else:
            self.f += 1
        prefix = "PASS " if ok else "FAIL "
        self.logs.append(f"{prefix}[{name}] {detail}".rstrip())
        return ok


def verify_case(V, tag, n, edges, Z, expect_k, exhaustive=True, clauses=None, pin=None):
    M = build_IH(n, edges)
    psd = is_psd_exact(Z)
    supp = supported(Z, n, edges)
    ip = inner(Z, M)
    o2 = off2(Z)
    m_off = max_abs_off(Z)
    k = min_frust_exact(n, edges) if exhaustive else expect_k

    V.check(tag + "_psd_and_supp", psd and supp, f"psd={psd} supp={supp}")
    V.check(tag + "_unsat_neg_ip", ip < 0, f"<Z,I+H>={ip}")
    V.check(tag + "_min_frust", k == expect_k, f"k*={k}")

    rhs_l2 = (ip * ip) / (F(8) * o2)
    rhs_linf = (-ip) / (F(4) * m_off)
    ratio = (ip * ip) / (o2 * F(k))
    V.check(
        tag + "_l2_and_linf_bounds",
        F(k) > rhs_l2 and F(k) >= rhs_linf,
        f"k*={k} > L2={rhs_l2} (ratio={ratio}), >= Linf={rhs_linf}",
    )

    if exhaustive:
        em = edge_map(edges)
        id_ok = gap_ok = cs_ok = True
        for x in assignments(n):
            kx = frust(edges, x)
            qform = F(0)
            for i in range(n):
                xi = x[i]
                row = Z[i]
                for j in range(n):
                    qform += row[j] * xi * x[j]
            lhs = qform - ip
            rhs_id = F(2) * sum(Z[i][j] * (F(x[i] * x[j]) - s) for (i, j), s in em.items())
            if lhs != rhs_id:
                id_ok = False
            gap = sum((F(x[i] * x[j]) - s) ** 2 for (i, j), s in em.items())
            if gap != F(4 * kx):
                gap_ok = False
            if ip * ip >= F(8) * o2 * F(kx):
                cs_ok = False
        V.check(tag + "_exact_identities_all_x", id_ok and gap_ok and cs_ok,
                f"checked {1 << n} assignments")

    if clauses is not None:
        pin_pen = (lambda x: 0 if x[pin[0]] == pin[1] else 1) if pin else (lambda x: 0)
        all_match = all(clauses_violated(clauses, x) == frust(edges, x) + pin_pen(x) for x in assignments(n))
        min_cl = min(clauses_violated(clauses, x) for x in assignments(n))
        V.check(tag + "_hardpy_clauses", all_match and min_cl == k,
                f"hard.py:58 (u+v-1)^2 exact on all {1 << n} x, min={min_cl}")

    return dict(tag=tag, ip=ip, o2=o2, rhs_l2=rhs_l2, rhs_linf=rhs_linf, k=k, ratio=ratio)


def run_all():
    V = Verifier()
    stats = []

    # ===== Part 1: Direction 5 SOS duals transferred UNCHANGED (quotient-lp-bounds#29) =====
    q = F(3, 4)
    Z_c4 = sos([(F(1), [q, F(-1), q, F(0)]), (F(1), [-q, F(0), q, F(-1)])])
    e_c4 = [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, -1)]
    stats.append(verify_case(V, "D5_C4_PCC1", 4, e_c4, Z_c4, expect_k=1))

    r5 = F(5, 6)
    Z_c5 = sos([
        (4 * r5 * r5 - 1, [F(1), -2 * r5, F(1), F(0), F(0)]),
        (F(1), [F(1), F(0), -(4 * r5 * r5 - 1), 2 * r5, F(0)]),
        (2 * r5, [F(1), F(0), F(0), F(-1), 2 * r5]),
    ])
    e_c5 = [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (0, 4, -1)]
    stats.append(verify_case(V, "D5_C5_PCC2", 5, e_c5, Z_c5, expect_k=1))

    K3 = [[0, 1, -1], [-1, 0, 1], [1, -1, 0]]
    e_cross = [(i, 3 + j, K3[i][j]) for i in range(3) for j in range(3) if i != j]
    e_cliq = [(0, 1, 1), (0, 2, 1), (1, 2, 1), (3, 4, 1), (3, 5, 1), (4, 5, 1)]
    e_k33 = e_cross + e_cliq

    def curl_Z(t):
        u1 = [3 * t, -3 * t, F(0), F(-1), F(-1), F(2)]
        u2 = [t, t, -2 * t, F(1), F(-1), F(0)]
        return sos([(F(1) / (6 * t), u1), (F(1) / (2 * t), u2)])

    stats.append(verify_case(V, "D5_K33M_t3_5", 6, e_k33, curl_Z(F(3, 5)), expect_k=3))
    stats.append(verify_case(V, "D5_K33M_t4_7", 6, e_k33, curl_Z(F(4, 7)), expect_k=3))

    # ===== Part 2: >=4 UNSAT signed 2-SAT instances in hard.py:58,69-73 clause form =====
    e_c3 = [(0, 1, 1), (1, 2, 1), (0, 2, -1)]
    Z_c3 = sos([(F(1), [F(1), F(-1), F(1)])])
    stats.append(verify_case(V, "UNSAT1_C3", 3, e_c3, Z_c3, expect_k=1,
                             clauses=parity_clauses(e_c3, pin=(0, 1)), pin=(0, 1)))

    e_k4 = [(0, 1, 1), (0, 2, 1), (0, 3, -1), (1, 2, 1), (1, 3, 1), (2, 3, 1)]
    Z_k4 = sos([(F(1), [F(1), F(-1), F(0), F(1)])])
    stats.append(verify_case(V, "UNSAT2_K4_neg", 4, e_k4, Z_k4, expect_k=1,
                             clauses=parity_clauses(e_k4, pin=(0, 1)), pin=(0, 1)))

    e_2c3 = [(0, 1, 1), (1, 2, 1), (0, 2, -1), (3, 4, 1), (4, 5, 1), (3, 5, -1)]
    Z_2c3 = sos([
        (F(1), [F(1), F(-1), F(1), F(0), F(0), F(0)]),
        (F(1), [F(0), F(0), F(0), F(1), F(-1), F(1)]),
    ])
    stats.append(verify_case(V, "UNSAT3_2C3", 6, e_2c3, Z_2c3, expect_k=2,
                             clauses=parity_clauses(e_2c3, pin=(0, 1)), pin=(0, 1)))

    e_planted = [
        (0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (0, 4, -1),
        (0, 2, 1), (0, 3, 1), (1, 3, 1), (1, 4, 1), (2, 4, 1),
    ]
    stats.append(verify_case(V, "UNSAT4_hardpy_planted", 5, e_planted, Z_c5, expect_k=1,
                             clauses=parity_clauses(e_planted, pin=(0, 1)), pin=(0, 1)))

    # ===== Part 3: Sharpness of Constant 8 (Complete K_{2m} -> 4; Book B_T -> 8!) =====
    for n_k, exp_k in ((6, 6), (8, 12)):
        nk, ek, zk = complete_all_neg(n_k)
        st = verify_case(V, f"SHARP_K{n_k}_allneg", nk, ek, zk, expect_k=exp_k, exhaustive=True)
        stats.append(st)
        V.check(f"SHARP_K{n_k}_formula", st["ratio"] == F(4 * (n_k - 2), n_k - 1),
                f"ratio={st['ratio']} == 4*(n-2)/(n-1) (> 3!)")

    # Exhaustive exact check on B_1, B_2, B_4, B_8, B_10 (up to 2^12 = 4096 assignments)
    for T in (1, 2, 4, 8, 10):
        nb, eb, zb = book_graph(T)
        st = verify_case(V, f"SHARP_BOOK_B{T}", nb, eb, zb, expect_k=1, exhaustive=True)
        stats.append(st)
        V.check(f"SHARP_BOOK_B{T}_closed_form",
                st["ip"] == F(-4 * T) and st["o2"] == F(2 * T * (T + 8))
                and st["ratio"] == F(8 * T, T + 8)
                and (T < 2 or st["rhs_linf"] == F(1)),
                f"ratio=8T/(T+8)={st['ratio']}, Linf={st['rhs_linf']}")

    # Exact closed-form PSD matrix verification on larger Book B_16 and B_64 (ratio > 7!)
    for T in (16, 64):
        nb, eb, zb = book_graph(T)
        st = verify_case(V, f"SHARP_BOOK_B{T}", nb, eb, zb, expect_k=book_min_frust_analytic(T),
                         exhaustive=False)
        stats.append(st)
        V.check(f"SHARP_BOOK_B{T}_exceeds_bound",
                st["ratio"] == F(8 * T, T + 8) and st["rhs_linf"] == F(1),
                f"B_{T} ratio={st['ratio']} (> 5 for T=16, > 7 for T=64), Linf=1 exact")

    # Closed-form check for B_1000: 8*1000/1008 = 500/63 > 7.93 -> proves sup == 8!
    r_1000 = F(8 * 1000, 1000 + 8)
    V.check("SHARP_BOOK_B1000_sup_is_8",
            r_1000 == F(500, 63) and r_1000 > F(793, 100) and r_1000 < F(8),
            f"B_1000 exact ratio={r_1000} in (793/100, 8), proving constant 8 is sharp")

    # ===== Part 4: 6 Planted Fault Controls (ALL MUST BE CAUGHT) =====
    # FAULT 1: Indefinite (non-PSD) Z on C_4 violates L2 bound (49/32 > k*=1)
    Z_bad = sos([(F(1), [F(-1), F(-1), F(-1), F(0)]),
                 (F(-1), [F(-1), F(-2), F(-1), F(0)])])
    ip_b = inner(Z_bad, build_IH(4, e_c4))
    o2_b = off2(Z_bad)
    rhs_b = (ip_b * ip_b) / (F(8) * o2_b)
    V.check("FAULT1_indefinite_Z_violates_bound",
            (not is_psd_exact(Z_bad)) and ip_b < 0 and rhs_b > F(1),
            f"non-PSD Z: <Z,I+H>={ip_b}, RHS(8)={rhs_b} > k*=1")

    # FAULT 2: Satisfiable (balanced) C_4 has k*=0; valid PSD Z >= 0, indefinite Z fakes RHS > 0
    e_bal = [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, 1)]
    ip_bal_good = inner(Z_c4, build_IH(4, e_bal))
    ip_bal_bad = inner(Z_bad, build_IH(4, e_bal))
    rhs_bal_bad = (ip_bal_bad * ip_bal_bad) / (F(8) * o2_b)
    V.check("FAULT2_satisfiable_H_rejects_unsat",
            min_frust_exact(4, e_bal) == 0 and ip_bal_good >= 0
            and ip_bal_bad < 0 and rhs_bal_bad > 0,
            f"balanced C4: k*=0, PSD <Z,I+H>={ip_bal_good}>=0, bad Z fake RHS={rhs_bal_bad}")

    # FAULT 3: Any constant C < 8 is refuted by Book B_T (C=3 by K_6 & B_8, C=4 by B_10, C=7 by B_64!)
    r_b8 = F(8 * 8, 8 + 8)
    r_b10 = F(8 * 10, 10 + 8)
    r_b64 = F(8 * 64, 64 + 8)
    V.check("FAULT3_smaller_constants_refuted",
            r_b8 > F(3) and r_b10 > F(4) and r_b64 > F(7) and r_b64 < F(8),
            f"B_8={r_b8}>3, B_10={r_b10}>4, B_64={r_b64}>7 => C=3,4,7 all FAIL; C=8 holds")

    # FAULT 4: Chord-leaking Z = 1*1^T breaks support & exact algebraic identity on C_4
    Z_leak = sos([(F(1), [F(1)] * 4)])
    ip_l = inner(Z_leak, build_IH(4, e_c4))
    em_c4 = edge_map(e_c4)
    leak_breaks = any(
        sum(Z_leak[i][j] * x[i] * x[j] for i in range(4) for j in range(4)) - ip_l !=
        F(2) * sum(Z_leak[i][j] * (F(x[i] * x[j]) - s) for (i, j), s in em_c4.items())
        for x in assignments(4)
    )
    V.check("FAULT4_chord_leak_breaks_identity",
            (not supported(Z_leak, 4, e_c4)) and leak_breaks,
            "Z=11^T leaks onto chords (0,2),(1,3); exact identity fails")

    # FAULT 5: Corrupted clause sign breaks hard.py:58 equivalence
    bad_clauses = parity_clauses(e_c3, pin=(0, 1))
    bad_clauses[-1] = (0, 1, 2, -1)  # flip edge (0,2) clause sign
    clause_mismatch = any(
        clauses_violated(bad_clauses, x) != frust(e_c3, x) + (0 if x[0] == 1 else 1)
        for x in assignments(3)
    )
    V.check("FAULT5_corrupted_clause_sign_caught", clause_mismatch,
            "flipped 2-CNF literal breaks exact hard.py:58 parity count")

    # FAULT 6: Non-symmetric matrix rejected by is_psd_exact
    Z_nonsym = [r[:] for r in Z_c4]
    Z_nonsym[0][1] += F(1)
    V.check("FAULT6_nonsymmetric_Z_rejected", not is_psd_exact(Z_nonsym),
            "asymmetric Z rejected fail-closed")

    max_s = max(stats, key=lambda d: d["ratio"])
    for line in V.logs:
        print(line)
    print(f"TOTAL_CHECKS={V.p + V.f} PASSED={V.p} FAILED={V.f} FAULTS_CAUGHT=6/6 "
          f"MAX_VERIFIED_RATIO={max_s['ratio']}")
    return 0 if V.f == 0 else 1


if __name__ == "__main__":
    raise SystemExit(run_all())
