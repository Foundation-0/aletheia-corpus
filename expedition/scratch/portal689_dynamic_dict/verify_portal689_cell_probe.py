#!/usr/bin/env python3
"""Portal 689 -- exact finite-operator tomography for arXiv:2612.15100v1
("Constant-Time Dynamic Dictionaries Need Randomness", Yingchareonthawornchai & Zuzic).

Clean-room, stdlib-only, int / fractions.Fraction only, zero bare asserts, deterministic.
No code was copied from the paper's Lean `anc/` tree. Section A re-states the published
exponent recurrences (`A_L`, and the `recParams`/`eMax` recurrence printed in
`anc/Solution/Defs.lean`) as mathematics and evaluates them.

Sections
  A  exponent recurrences: A_L = 40 A_{L-1}^2, Lean E(d) = eMax d 0 1 0 0, 128^(2^d) crossover
  B  depth-zero lemma as an exact covering/counting inequality (+ Fano negative control)
  C  one-probe membership: exact cell-capacity law (exhaustive over all decoders) and
     the resulting one-probe dichotomy (short keys feasible / 2 log N keys infeasible)
  D  replay lemma: counting identities + a fully deterministic witness (Z found by
     conditional expectations) and an executed replay of r+1 snapshots
  E  pinning-lemma union-bound constants (tight at w = 4, fails at w = 3)
  F  induction bookkeeping (N1)-(N5) as exact exponent inequalities
  G  endgame arithmetic (Thm 6.3) incl. the exact 2^64 / 1/12 boundary
  H  asymptotic-scale audit of the Lean statements (non-vacuity witness, triviality window)
  I  Appendix A short-key structure executed as a probe-counted cell machine (positive control)
  J  static FKS (2-level) + rebuild-on-insert: O(1)-probe lookups, polynomial cell changes
  K  headroom dichotomy predicates (exact, log-free)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import time
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path

CHECKS: list[dict] = []


def check(name: str, cond: bool, detail: object = None) -> None:
    CHECKS.append({"name": name, "ok": bool(cond), "detail": detail})


# --------------------------------------------------------------------------- exact exp bounds
def exp_lower(x: Q, terms: int = 40) -> Q:
    """Partial Taylor sum: a rational lower bound for e^x when x >= 0."""
    s, t = Q(0), Q(1)
    for k in range(terms):
        s += t
        t = t * x / (k + 1)
    return s


def exp_upper(x: Q, terms: int = 40) -> Q:
    """Rational upper bound for e^x, 0 <= x < terms+1 (geometric tail bound)."""
    s, t = Q(0), Q(1)
    for k in range(terms):
        s += t
        t = t * x / (k + 1)
    return s + t / (1 - x / (terms + 1))


def ilog2_ceil(n: int) -> int:
    return (n - 1).bit_length() if n > 1 else 0


# =========================================================================== A
def A_paper(L: int) -> int:
    a = 4
    for _ in range(L):
        a = 40 * a * a
    return a


@lru_cache(maxsize=None)
def rec_params(L: int, a: int, b: int) -> tuple[int, int]:
    if L == 0:
        return (a + b + 2, 1)
    dO, eO = rec_params(L - 1, a + 1, b + 1)
    rE = dO + a + 3
    bIn = rE + max(dO + 3, eO + b + 3)
    aIn = a + 3 * rE + 4
    dI, eI = rec_params(L - 1, aIn, bIn + 1)
    return (max(dO + rE + 2, dI + 3 * rE + a + 5), max(eO, bIn) + rE + eI + 2)


@lru_cache(maxsize=None)
def e_max(L: int, a: int, b: int, c: int, lam: int) -> int:
    if L == 0:
        return a + b + c + lam + 10
    dO, eO = rec_params(L - 1, a + 1, b + 1)
    rE = dO + a + 3
    bIn = rE + max(dO + 3, eO + b + 3)
    aIn = a + 3 * rE + 4
    dI, _ = rec_params(L - 1, aIn, bIn + 1)
    dL = rec_params(L, a, b)[0]
    cIn = a + 3 * rE + dI + c + 4
    eL = dL + bIn + 5 * rE + 2 * a + dI + c + lam + 20
    return max(eL, e_max(L - 1, aIn, bIn + 1, cIn, lam), e_max(L - 1, a + 1, b + 1, c, lam + rE + 1))


def depth_exp(d: int) -> int:
    return e_max(d, 0, 1, 0, 0)


def section_A() -> dict:
    out = {}
    for L in range(0, 7):
        check(f"A1 40*A_{L} == 160^(2^{L})", 40 * A_paper(L) == 160 ** (2 ** L))
    for L in range(1, 7):
        check(f"A1b 40*A_{L} == (40*A_{L-1})^2", 40 * A_paper(L) == (40 * A_paper(L - 1)) ** 2)
    doc = {1: 199, 2: 25059, 3: 199641530, 4: 7150971798036785}
    E = {d: depth_exp(d) for d in range(0, 7)}
    for d, v in doc.items():
        check(f"A2 depthExp({d}) == {v} (Defs.lean docstring)", E[d] == v, E[d])
    for d in range(0, 7):
        check(f"A3 depthExp({d}) <= 128^(2^{d})", E[d] <= 128 ** (2 ** d))
        check(f"A3b depthExp({d}) <= 3*128^(2^{d}-1)+8", E[d] <= 3 * 128 ** (2 ** d - 1) + 8)
    worst = Q(0)
    for L in range(0, 5):
        for a in range(0, 7):
            for b in range(0, 7):
                dP, eP = rec_params(L, a, b)
                bound = 40 ** (2 ** L - 1) * (a + b + 2) if L > 0 else (a + b + 2)
                ok = dP <= bound and eP <= bound
                check(f"A4 recParams({L},{a},{b}) <= 40^(2^L-1)(a+b+2)", ok)
                worst = max(worst, Q(max(dP, eP), bound))
    out["recParams_max_ratio_to_bound"] = str(worst)
    # paper 2A_d = 160^(2^d)/20 vs Lean-exposed 128^(2^d): Lean smaller iff d >= 4
    cross = []
    for d in range(1, 9):
        lean_smaller = 20 * 128 ** (2 ** d) < 160 ** (2 ** d)
        cross.append([d, lean_smaller])
        check(f"A5 [128^(2^{d}) < 2A_{d}] == [d>=4]", lean_smaller == (d >= 4))
    # actual E(d) is far below both exposed bounds
    for d in range(1, 6):
        check(f"A6 depthExp({d}) < 2A_{d}", 20 * E[d] < 160 ** (2 ** d))
    out["depthExp"] = {str(d): E[d] for d in range(0, 6)}
    out["A_paper"] = {str(L): A_paper(L) for L in range(0, 4)}
    out["eps_d_lean_vs_paper"] = {
        str(d): {"lean": f"1/{2 * 128 ** (2 ** d)}", "paper": f"1/{4 * A_paper(d)}"} for d in (1, 2)
    }
    out["crossover_128_vs_2A"] = cross
    return out


# =========================================================================== B
def section_B() -> dict:
    out = {}
    # B1: e^{3/4} > 2  <=>  e^3 > 16
    check("B1 e^3 > 16 (so 2 < e^{3/4})", exp_lower(Q(3)) > 16, str(exp_lower(Q(3), 20)))
    # B2: exact counting form of Lemma 3.1 (rho = 1): 2^B C(LN, N') < C(|U|-|X0|, N')
    n_cases = 0
    tightest = None
    for N in range(1, 13):
        for Lam in (1, 2, 3):
            for Np in range(1, N + 1):
                for x0 in range(0, N - Np + 1):
                    for U in range(8 * Lam * N, 8 * Lam * N + 12):
                        B = Np  # largest allowed by B <= rho N'
                        lhs = 2 ** B * comb(Lam * N, Np)
                        rhs = comb(U - x0, Np)
                        n_cases += 1
                        if not lhs < rhs:
                            check(f"B2 depth-0 count N={N} L={Lam} N'={Np} X0={x0} U={U}", False)
                        r = Q(rhs, lhs)
                        tightest = r if tightest is None or r < tightest else tightest
    check("B2 depth-0 exact count holds on full grid", True, n_cases)
    out["B2_cases"] = n_cases
    out["B2_min_margin_ratio"] = str(tightest)
    # B3: Fano negative control. u=7 keys, Lambda*N = 3, batch size N'=2.
    # A depth-0 player survives one batch iff its <=2^B answer-sets (size<=3) cover all pairs.
    fano = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
    covered = {p for t in fano for p in combinations(t, 2)}
    check("B3 Fano: 7 triples cover all 21 pairs (B=3 bits suffice)", len(covered) == 21)
    # B = 2: any 4 triples cover <= 12 < 21 pairs -> exhaustive over all 4-sets of triples
    triples = list(combinations(range(7), 3))
    best4 = max(len({p for t in four for p in combinations(t, 2)}) for four in combinations(triples, 4))
    check("B3 exhaustive: no 4 triples cover 21 pairs (B=2 fails)", best4 < 21, best4)
    check("B3 counting bound ceil(C(7,2)/C(3,2)) = 7 is exactly achieved", -(-comb(7, 2) // comb(3, 2)) == 7)
    check("B3 room hypothesis rho|U| >= 8 Lambda N violated here (7 < 24)", 7 < 8 * 1 * 3)
    out["B3_fano_min_advice_bits"] = 3
    # B4: long advice beats depth-0 (negative control): 2^B >= C(u,N') => survive by naming Y
    for u, n in ((10, 3), (12, 4)):
        Bneed = ilog2_ceil(comb(u, n))
        check(f"B4 u={u} N'={n}: B={Bneed} bits name every batch (bound fails)", 2 ** Bneed >= comb(u, n))
    return out


# =========================================================================== C
def cell_capacity_bruteforce(k: int, w: int, N: int) -> bool:
    """Exists decoders f_1..f_k : [2^w] -> {0,1} realising every subset of size <= N?"""
    vals = 1 << w
    need = {s for s in product((0, 1), repeat=k) if sum(s) <= N}
    for decs in product(range(1 << vals), repeat=k):
        realised = {tuple((decs[i] >> v) & 1 for i in range(k)) for v in range(vals)}
        if need <= realised:
            return True
    return False


def cell_capacity_formula(k: int, w: int, N: int) -> bool:
    return sum(comb(k, i) for i in range(0, min(N, k) + 1)) <= (1 << w)


def kmax(w: int, N: int) -> int:
    k = 0
    while cell_capacity_formula(k + 1, w, N):
        k += 1
        if k > 1 << 20:
            break
    return k


def one_probe_feasible(N: int, w: int, C: int) -> bool:
    """Static (hence also dynamic) one-probe membership for all <=N-sets in C*N cells."""
    return (1 << w) <= C * N * kmax(w, N)


def section_C() -> dict:
    out = {}
    n = 0
    for w, kmx in ((1, 5), (2, 4)):
        for k in range(1, kmx + 1):
            for N in range(1, k + 1):
                bf = cell_capacity_bruteforce(k, w, N)
                fm = cell_capacity_formula(k, w, N)
                n += 1
                check(f"C1 cell law k={k} w={w} N={N} bruteforce==formula", bf == fm, [bf, fm])
    out["C1_exhaustive_cases"] = n
    # C2: middle regime w = 2j (N = 2^j): one probe infeasible for all j >= j0(C)
    thr = {}
    for C in (1, 4, 16):
        last_feasible = None
        for j in range(3, 41):
            if one_probe_feasible(1 << j, 2 * j, C):
                last_feasible = j
        thr[str(C)] = last_feasible
        for j in range(3, 41):
            pred = (1 << j) <= 2 * C * j  # exact closed form when w <= N
            check(f"C2 C={C} j={j}: one-probe feasible iff 2^j <= 2Cj", one_probe_feasible(1 << j, 2 * j, C) == pred)
    out["C2_last_feasible_j_at_w_eq_2logN"] = thr
    # C3: short-key end: w = j + l. Feasible iff 2^l <= C*w (bitmap regime of Appendix A).
    for C in (1, 2):
        for j in (8, 12, 16, 20):
            N = 1 << j
            for l in range(0, 12):
                w = j + l
                if w > N:
                    continue
                check(f"C3 C={C} j={j} l={l}: feasible iff 2^l <= C*w",
                      one_probe_feasible(N, w, C) == ((1 << l) <= C * w))
    # C4: long-key end (w > N): one probe still infeasible in linear space
    for N, w in ((4, 64), (8, 256), (16, 1024)):
        check(f"C4 long keys N={N} w={w}: one probe infeasible", not one_probe_feasible(N, w, 4))
    # C5: the paper's own pinning route (Sec 3.2) needs q=floor(N/w) >= 8C at w=2j
    first = None
    for j in range(2, 40):
        q = (1 << j) // (2 * j)
        if q >= 8 and first is None:
            first = j
        if first is not None:
            check(f"C5 j={j}: (q/S)2^w >= 8N with C=1", q * (1 << j) >= 8 * (1 << j))
    out["C5_first_j_paper_pinning_room"] = first
    return out


# =========================================================================== D
def lcg(seed: int):
    x = seed
    while True:
        x = (6364136223846793005 * x + 1442695040888963407) % (1 << 64)
        yield x >> 33


def section_D() -> dict:
    out = {}
    # D1: C(r+1,2) * rho/(4(r+1)^2) < rho/8 for all r
    check("D1 pair-collision count < rho|U|/8 (r=1..2000)",
          all(Q(comb(r + 1, 2), 4 * (r + 1) ** 2) < Q(1, 8) for r in range(1, 2001)))
    check("D2 e^5 > 100 (so (1-p)^{rho(r+1)/2} <= e^-5 < 1/100)", exp_lower(Q(5)) > 100)
    check("D3 (24/25)(3/8) > 1/3", Q(24, 25) * Q(3, 8) > Q(1, 3))
    # D4: advice-length accounting: log2 #advice <= B' with c0 = 2^15
    c0 = 1 << 15
    bad = 0
    tot = 0
    for w in (8, 16, 32):
        for S in (16, 200, 1 << min(w, 12)):
            for rho in (Q(1), Q(1, 4)):
                for r in (int(10 / rho), 64, 255):
                    for D in (1, 17, 255):
                        for B in (0, 5, 100):
                            if S > 2 ** w or r > 2 ** w or D > 2 ** w or r < 10 / rho:
                                continue
                            p = Q(10) / (rho * (r + 1))
                            zbits = 2 * w * 4 * p * S + ilog2_ceil(S + 1)
                            zbound = 8 * w * p * S + w + 1
                            cbits = 3 * w * D + ilog2_ceil(D + 1)
                            cbound = 3 * w * D + w + 1
                            Bp = (r + 1) * B + c0 * (Q(S) / (rho * r) + D) * w
                            tot += 1
                            if not (zbits <= zbound and cbits <= cbound and zbound + (r + 1) * B + cbound <= Bp
                                    and 4 * p * S <= Q(40) * S / (rho * r)):
                                bad += 1
    check("D4 advice accounting (S+1)2^{8wpS}(2^B)^{r+1}(D+1)2^{3wD} <= 2^{B'}", bad == 0, [tot, bad])
    # D5: deterministic replay witness
    S, r, w = 211, 99, 16
    U = [x for x in range(400) if x % S != S - 1]
    a = lambda j, x: ((x + 1) * (j + 1) - 1) % S  # noqa: E731
    agree_max = max(sum(1 for x in U if a(i, x) == a(j, x)) for i in range(r + 1) for j in range(i + 1, r + 1))
    rho = Q(1)
    thr = rho * len(U) / (4 * (r + 1) ** 2)
    check("D5a pairwise agreement < rho|U|/(4(r+1)^2)", agree_max < thr, [agree_max, str(thr)])
    first_cells = {x: [a(j, x) for j in range(r + 1)] for x in U}
    good = [x for x in U if len(set(first_cells[x])) == r + 1]
    check("D5b good keys > 3 rho|U|/8", Q(len(good)) > Q(3, 8) * len(U), len(good))
    # conditional expectations: potential = E|Z|/(4pS) + E[#fail good]/(|good|/25) < 1
    p = Q(10) / (rho * (r + 1))
    qf = 1 - p
    qpow = [qf ** k for k in range(r + 2)]
    keys_of_cell: dict[int, list[int]] = {c: [] for c in range(S)}
    for x in good:
        for c in set(first_cells[x]):
            keys_of_cell[c].append(x)
    undecided = {x: r + 1 for x in good}
    dead: set[int] = set()
    zin = 0
    und_cells = S
    fail_exp = sum(qpow[undecided[x]] for x in good)
    size_cap = 4 * p * S
    fail_cap = Q(len(good), 25)
    psi0 = (zin + p * und_cells) / size_cap + fail_exp / fail_cap
    check("D5c initial potential < 1 (probabilistic step is sound)", psi0 < 1, float(psi0))
    Z: list[int] = []
    for c in range(S):
        aff = [x for x in keys_of_cell[c] if x not in dead]
        # option IN
        f_in = fail_exp - sum(qpow[undecided[x]] for x in aff)
        psi_in = (zin + 1 + p * (und_cells - 1)) / size_cap + f_in / fail_cap
        f_out = fail_exp + sum(qpow[undecided[x] - 1] - qpow[undecided[x]] for x in aff)
        psi_out = (zin + p * (und_cells - 1)) / size_cap + f_out / fail_cap
        und_cells -= 1
        if psi_in < psi_out:
            Z.append(c)
            zin += 1
            fail_exp = f_in
            dead.update(aff)
        else:
            fail_exp = f_out
            for x in aff:
                undecided[x] -= 1
    Zs = set(Z)
    active = [x for x in U if any(a(j, x) in Zs for j in range(r + 1))]
    check("D5d |Z| <= 4pS", len(Z) <= size_cap, [len(Z), str(size_cap)])
    check("D5e active keys > rho|U|/3", Q(len(active)) > Q(len(U), 3), len(active))
    # executed replay: snapshots M^(j) with one change each; depth-1 trees
    g = lcg(689)
    M0 = [next(g) % (1 << w) for _ in range(S)]
    mems = [M0]
    changes = []
    for j in range(1, r + 1):
        Mj = list(mems[-1])
        z = (7 * j) % S
        y = (j * 31 + 5) % (1 << w)
        if Mj[z] != y:
            changes.append((z, j, y))
        Mj[z] = y
        mems.append(Mj)
    D = len(changes)
    tree = lambda j, x, M: int(M[a(j, x)] % 64 == x % 64)  # noqa: E731
    pos = [{x for x in U if tree(j, x, mems[j])} for j in range(r + 1)]
    X = set.intersection(*pos)
    LamN = max(len(s) for s in pos)
    cz = {z: M0[z] for z in Z}

    def val(j: int, z: int):
        best = None
        for (zz, i, y) in changes:
            if zz == z and i <= j and (best is None or i > best[0]):
                best = (i, y)
        if best is not None:
            return best[1]
        return cz.get(z)

    mism = 0
    ans1 = set()
    for x in active:
        jx = min(j for j in range(r + 1) if a(j, x) in Zs)
        v = val(jx, a(jx, x))
        replayed = int(v % 64 == x % 64)  # depth-0 tree: no memory read at all
        if replayed != tree(jx, x, mems[jx]):
            mism += 1
        if replayed:
            ans1.add(x)
    check("D5f replayed depth-0 answers == snapshot j(x) answers (all active keys)", mism == 0, mism)
    check("D5g sum dist(M^(j-1),M^(j)) <= D", sum(
        sum(1 for c in range(S) if mems[j - 1][c] != mems[j][c]) for j in range(1, r + 1)) <= D)
    check("D5h no false negatives on X", all(x in ans1 for x in X if x in set(active)))
    check("D5i positives <= (r+1) Lambda N", len(ans1) <= (r + 1) * LamN, [len(ans1), (r + 1) * LamN])
    out.update(D5={"S": S, "r": r, "w": w, "|U|": len(U), "good": len(good), "|Z|": len(Z),
                   "4pS": str(size_cap), "active": len(active), "D": D, "LambdaN": LamN,
                   "|X|": len(X), "replay_positives": len(ans1), "Z_sha256":
                   hashlib.sha256(",".join(map(str, Z)).encode()).hexdigest()})
    return out


# =========================================================================== E
def section_E() -> dict:
    out = {}
    ok3 = all(3 * (w + 1) + 2 ** B <= 2 ** (B + w) for w in range(4, 81) for B in range(0, 81))
    check("E1 3(w+1)+2^B <= 2^(B+w) for 4<=w<=80, 0<=B<=80", ok3)
    check("E1 tight: equality at w=4,B=0 (16=16)", 3 * 5 + 1 == 2 ** 4)
    check("E1 negative control w=3,B=0 fails (13>8)", not (3 * 4 + 1 <= 2 ** 3))
    ok2 = all(2 * (w + 1) + 2 ** B <= 2 ** (B + w) for w in range(4, 81) for B in range(0, 81))
    check("E2 2(w+1)+2^B <= 2^(B+w) for w>=4", ok2)
    check("E2 negative control w=3,B=0 fails (9>8)", not (2 * 4 + 1 <= 2 ** 3))
    strict_min = min(w for w in range(1, 40) if all(3 * (w + 1) + 2 ** B < 2 ** (B + w) for B in range(0, 60)))
    check("E3 strict form (Lean FirstProbe:37 uses w>=24) first holds at w=5", strict_min == 5, strict_min)
    # exponent step: q >= 512 w(B+w)/eps  =>  eps q/(64(w+1)) >= 4(B+w), for w >= 1
    okq = True
    for w in range(1, 40):
        for B in range(0, 40):
            for eps in (Q(1, 2), Q(1, 7), Q(1, 1000)):
                q = 512 * w * (B + w) / eps
                okq &= eps * q / (64 * (w + 1)) >= 4 * (B + w)
    check("E4 Chernoff exponent >= 4(B+w)", okq)
    # c0 = 2^15 bookkeeping of Lemma 4.1 output
    c0 = 1 << 15
    okc = all((w + 1) <= c0 * w and Q(1, 128) >= Q(1, c0) and 2 * (w + 1) * Q(1, 64) <= c0 * w
              and Q(1, 64 * 32 * w) >= Q(1, c0 * w) for w in range(1, 200))
    check("E5 c0=2^15 absorbs |Q|,|U'|,(b) factors", okc)
    # Step-1 expectation identity
    okid = all(Q(q, 2 * Cm) * Q(1, 2 * (w + 1)) * Q(Cm, 2) == Q(q, 8 * (w + 1))
               for q in (3, 50) for Cm in (60, 999) for w in (4, 9))
    check("E6 E|A_v cap P_m|/2^{m+1} identity = eps q/(8(w+1)) (eps,|U| cancel)", okid)
    return out


# =========================================================================== F
def section_F() -> dict:
    fails = []
    n = 0
    As = sorted(set([A_paper(L) for L in range(0, 3)] + list(range(4, 120, 7))))
    for A in As:
        for s in range(1, 120):
            ineqs = {
                "N1a 18A2s>=8As+s+3": 18 * A * A * s >= 8 * A * s + s + 3,
                "N1b 8A2s>=8As+s+3": 8 * A * A * s >= 8 * A * s + s + 3,
                "N2a s+12As+3<=20As": s + 12 * A * s + 3 <= 20 * A * s,
                "N2b 2A2s>=4As+3": 2 * A * A * s >= 4 * A * s + 3,
                "N2c 2A*20As==40A2s": 2 * A * (20 * A * s) == 40 * A * A * s,
                "N3 4As>=s+1": 4 * A * s >= s + 1,
                "N4a 40A2s-4As>=A(s+1)+1": 40 * A * A * s - 4 * A * s >= A * (s + 1) + 1,
                "N4b 4As-s-2>=A(s+1)+1": 4 * A * s - s - 2 >= A * (s + 1) + 1,
                "N4c 80A2s>=2A(s+1)+4As+1": 80 * A * A * s >= 2 * A * (s + 1) + 4 * A * s + 1,
                "N5a 3As>=A+s+2": 3 * A * s >= A + s + 2,
                "N5b 20A2s+8As+1<=40A2s-1": 20 * A * A * s + 8 * A * s + 1 <= 40 * A * A * s - 1,
                "N5c A(s+1)<=20A2s+8As": A * (s + 1) <= 20 * A * A * s + 8 * A * s,
            }
            for k, v in ineqs.items():
                n += 1
                if not v:
                    fails.append([k, A, s])
    check("F1 all (N1)-(N5) exponent inequalities (A>=4, 1<=s<120)", not fails, fails[:5])
    # F2: concrete big-int instance of (N5) batch bound at beta = c0^3 = 2^45, A=4, s=1
    beta = 1 << 45
    A, s = 4, 1
    lhs = beta ** (A * (s + 1)) + 2 * beta ** (4 * A * s) * 2 * beta ** (4 * A * s) * beta ** (20 * A * A * s)
    rhs = beta ** (40 * A * A * s) - beta ** (20 * A * A * s)
    check("F2 (N5) batches: K_out + 4 beta^{8As+20A^2s} <= K - beta^{20A^2s} (beta=2^45,A=4,s=1)", lhs <= rhs)
    # F3: negative control -- the squaring is needed: with A_L = 40 A (no square) N5b-type room fails
    check("F3 negative control: linear recurrence A_L=40A breaks inner-slack closure (20As^o vs 40A s)",
          not (20 * (40 * 4) * 1 >= 20 * 4 * (20 * 4 * 1)))
    return {"F_cases": n}


# =========================================================================== G
def section_G() -> dict:
    out = {}
    for j in range(5, 10):  # Phi = 2^(2^j), loglog Phi = j
        T = Q(j, 2) - Q(5, 2)
        d = int(2 * T) + 1
        check(f"G1 j={j}: d=floor(2T)+1 == j-4", d == j - 4)
        check(f"G1 j={j}: 16*2^d <= log2 Phi (equality)", 16 * 2 ** d == 2 ** j)
        check(f"G1 j={j}: 160^(2^d) <= Phi^(1/2)", 160 ** (2 ** d) <= 2 ** (2 ** (j - 1)))
        check(f"G1 j={j}: 2A_d <= Phi/4", 4 * 2 * A_paper(d) <= 2 ** (2 ** j))
        check(f"G1 j={j}: Lean 4*128^(2^d) <= Phi", 4 * 128 ** (2 ** d) <= 2 ** (2 ** j))
    check("G2 160^16 < 2^128 (log2 160 < 8)", 160 ** 16 < 2 ** 128)
    okw = all(Q(2 ** (3 * k), 2 * k ** 6) - 2 >= k for k in range(32, 400))
    check("G3 w^3/(2 log^6 w) - 2 >= log w for w=2^k, k in [32,400)", okw)
    kfail = max(k for k in range(1, 400) if not (Q(2 ** (3 * k), 2 * k ** 6) - 2 >= k))
    out["G3_last_failing_k"] = kfail
    check("G3 boundary: inequality fails for some small k (sharpness exists)", kfail < 32, kfail)
    check("G4 21^d < (2^d)^5 for d=1..64", all(21 ** d < 32 ** d for d in range(1, 65)))
    # (1/2)x - 5/2 >= x/12  <=>  x >= 6  (x = loglog Phi); equality at x = 6 (Phi = 2^64)
    check("G5 (1/2)x-5/2 >= x/12 iff x>=6 (x in [0,64])",
          all((Q(x, 2) - Q(5, 2) >= Q(x, 12)) == (x >= 6) for x in range(0, 65)))
    check("G5 equality exactly at Phi=2^64", Q(6, 2) - Q(5, 2) == Q(6, 12))
    check("G6 cor:long (1/4)x-5/4 >= x/24 iff x>=6",
          all((Q(x, 4) - Q(5, 4) >= Q(x, 24)) == (x >= 6) for x in range(0, 65)))
    check("G7 thm_explicit coefficient vanishes at Phi=2^32", Q(5, 2) - Q(5, 2) == 0)
    return out


# =========================================================================== H
def section_H() -> dict:
    out = {}
    # H1: non-vacuity witness for thm_general_worst_case numeric hypotheses (d=1, C=1)
    d, C = 1, 1
    beta = 10 ** 6 * 21 ** d
    E = 128 ** (2 ** d)
    N = beta ** E
    w = (N * beta ** E).bit_length()
    ok = (w <= beta and 10 ** 6 * C <= beta and 10 ** 6 * 21 ** d <= beta and beta ** E <= N
          and N * beta ** E <= 2 ** w)
    check("H1 thm_general_worst_case hypotheses satisfiable (d=1, beta=21e6)", ok,
          {"log2N_bits": N.bit_length(), "w": w})
    # H2: at minimal beta the Lean bound is beta/(2e6*21^d)*N = N/2 < N = trivial bound
    check("H2 Lean bound factor at minimal beta is exactly 1/2", Q(beta, 2 * 10 ** 6 * 21 ** d) == Q(1, 2))
    beta_nt = 2 * 10 ** 6 * 21 ** d + 1
    out["H2_log2N_needed_for_bound_gt_trivial_d1"] = (beta_nt ** E).bit_length()
    check("H2 nontrivial regime needs log2 N > 400000 for d=1", (beta_nt ** E).bit_length() > 400000)
    # H3: thm_main needs Phi >= 2^64 at w = 2 log N: log2 N = y * 2^64 with 2^(y-65) >= y
    def ok_y(p: int, q: int) -> bool:  # y = p/q: 2^((p-65q)/q) >= p/q  <=>  2^(p-65q) q^q >= p^q
        e = p - 65 * q
        if e < 0:
            return False
        return (1 << e) * q ** q >= p ** q

    qd = 256
    lo, hi = 66 * qd, 80 * qd
    check("H3 bracket endpoints", (not ok_y(lo, qd)) and ok_y(hi, qd))
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok_y(mid, qd):
            hi = mid
        else:
            lo = mid
    out["H3_y_star_bracket"] = [f"{lo}/{qd}", f"{hi}/{qd}"]
    check("H3 y* in (71,72): log2 N >= ~71.17 * 2^64 ~ 1.3e21 for Phi >= 2^64", 71 * qd < hi <= 72 * qd)
    # per-op bound of thm_main at that N: (1/24) log2 log2 log2 N with log2 log2 N ~ 70.2
    check("H4 (1/24)*log2log2log2 N < 1 at that N (log2log2N < 2^24)", 71 < 2 ** 24)
    # H5: Lean thm_tradeoff exponent for d=1 is 1/32768; N^eps >= 2 needs N >= 2^32768
    check("H5 eps_1(Lean)=1/32768, eps_1(paper)=1/2560", 2 * 128 ** 2 == 32768 and 4 * A_paper(1) == 2560)
    return out


# =========================================================================== I
class CellMachine:
    def __init__(self, ncells: int, w: int):
        self.mem = [0] * ncells
        self.w = w
        self.probes = 0
        self.changes = 0
        self.overflow = False

    def read(self, a: int) -> int:
        self.probes += 1
        return self.mem[a]

    def write(self, a: int, v: int) -> None:
        self.probes += 1
        if v < 0 or v >= (1 << self.w):
            self.overflow = True
        if self.mem[a] != v:
            self.changes += 1
        self.mem[a] = v


class ShortKeyTrie:
    """Appendix A structure (bucket + trie of multi-remainder leaves), probe-counted."""

    def __init__(self, N: int, w: int, c: int):
        self.N, self.w, self.c = N, w, c
        self.t = ilog2_ceil(N)
        self.l = w - self.t
        self.bitmap = (1 << self.l) <= w
        self.K = ilog2_ceil(w)
        self.root = 1 << self.t
        self.counter = self.root
        self.pool_base = self.root + 1
        self.pool = 4 * c * N
        self.m = CellMachine(self.root + 1 + self.pool, w)
        if not self.bitmap:
            self.b = (w - self.K - 2) // self.l
            g = 1
            while g * 2 <= self.b:
                g *= 2
            self.g = g
            self.lg = g.bit_length() - 1
            self.h = -(-self.l // self.lg)
        self.max_used = 0

    # encoding
    def enc_leaf(self, rems: list[int]) -> int:
        v = len(rems) << 1
        for i, r in enumerate(rems):
            v |= r << (1 + self.K + i * self.l)
        return v

    def dec_leaf(self, v: int) -> list[int]:
        k = (v >> 1) & ((1 << self.K) - 1)
        return [(v >> (1 + self.K + i * self.l)) & ((1 << self.l) - 1) for i in range(k)]

    def digit(self, r: int, depth: int) -> int:
        rp = r << (self.h * self.lg - self.l)
        return (rp >> (self.h * self.lg - (depth + 1) * self.lg)) & (self.g - 1)

    def descend(self, x: int):
        bkt, r = x >> self.l, x & ((1 << self.l) - 1)
        addr, depth = bkt, 0
        while True:
            v = self.m.read(addr)
            if v & 1:
                addr = self.pool_base + (v >> 1) + self.digit(r, depth)
                depth += 1
            else:
                return addr, depth, v, r

    def lookup(self, x: int) -> bool:
        if self.bitmap:
            v = self.m.read(x >> self.l)
            return bool((v >> (x & ((1 << self.l) - 1))) & 1)
        _, _, v, r = self.descend(x)
        return r in self.dec_leaf(v)

    def insert(self, x: int) -> None:
        if self.bitmap:
            a, bit = x >> self.l, x & ((1 << self.l) - 1)
            v = self.m.read(a)
            if not (v >> bit) & 1:
                self.m.write(a, v | (1 << bit))
            return
        addr, depth, v, r = self.descend(x)
        rems = self.dec_leaf(v)
        if r in rems:
            return
        if len(rems) < self.b:
            self.m.write(addr, self.enc_leaf(rems + [r]))
            return
        self.split(addr, depth, rems + [r])

    def split(self, addr: int, depth: int, rems: list[int]) -> None:
        while True:
            start = self.m.read(self.counter)
            self.m.write(self.counter, start + self.g)
            self.max_used = max(self.max_used, start + self.g)
            self.m.write(addr, (start << 1) | 1)
            groups: dict[int, list[int]] = {}
            for r in rems:
                groups.setdefault(self.digit(r, depth), []).append(r)
            if len(groups) == 1 and len(rems) > self.b:
                (dg, rs), = groups.items()
                addr, depth, rems = self.pool_base + start + dg, depth + 1, rs
                continue
            for dg, rs in groups.items():
                self.m.write(self.pool_base + start + dg, self.enc_leaf(rs))
            return

    def delete(self, x: int) -> None:
        if self.bitmap:
            a, bit = x >> self.l, x & ((1 << self.l) - 1)
            v = self.m.read(a)
            if (v >> bit) & 1:
                self.m.write(a, v & ~(1 << bit))
            return
        addr, _, v, r = self.descend(x)
        rems = self.dec_leaf(v)
        if r in rems:
            rems.remove(r)
            self.m.write(addr, self.enc_leaf(rems))


def workloads(N: int, w: int, l: int):
    U = 1 << w
    # W1 clustered: fill whole buckets (forces deepest splits), interleaved lookups
    ops = []
    per = 1 << l
    keys = [bk * per + rr for bk in range(0, N // per + 1) for rr in range(per)][:N]
    for i, k in enumerate(keys):
        ops.append(("i", k))
        if len(ops) < 2 * N:
            ops.append(("q", (k + 1 + 3 * i) % U))
    yield "clustered", ops[:2 * N]
    # W2 pseudo-random mix with cap N
    g = lcg(4242)
    present: set[int] = set()
    ops = []
    for _ in range(2 * N):
        z = next(g)
        x = z % U
        kind = z % 7
        if kind < 3 and len(present) < N:
            ops.append(("i", x))
            present.add(x)
        elif kind == 3 and present:
            y = sorted(present)[z % len(present)]
            ops.append(("d", y))
            present.discard(y)
        else:
            ops.append(("q", x))
    yield "random", ops
    # W3 churn within one bucket region
    ops = []
    base = [5 * per + rr for rr in range(per)]
    while len(ops) < 2 * N:
        for k in base:
            ops.append(("i", k))
        for k in base[::2]:
            ops.append(("d", k))
        for k in base:
            ops.append(("q", k))
    yield "churn", ops[:2 * N]


def section_I() -> dict:
    out = {}
    for (N, w, c) in ((1024, 14, 2), (4096, 17, 3), (1024, 13, 1)):
        t = ilog2_ceil(N)
        # hypothesis of Prop A.1: log2 N <= w <= log2 N + c log2 log2 N  (exact: 2^(w-t) <= t^c, t=log2 N)
        check(f"I0 N={N} w={w} c={c}: w <= log2N + c log2log2N", (1 << (w - t)) <= t ** c)
        for name, ops in workloads(N, w, w - t):
            ds = ShortKeyTrie(N, w, c)
            truth: set[int] = set()
            wrong = 0
            for op, x in ops:
                if op == "i":
                    ds.insert(x)
                    truth.add(x)
                elif op == "d":
                    ds.delete(x)
                    truth.discard(x)
                else:
                    wrong += int(ds.lookup(x) != (x in truth))
            m = len(ops)
            cells = len(ds.m.mem)
            tag = f"N={N} w={w} c={c} {name}"
            check(f"I1 {tag}: all lookups correct", wrong == 0, wrong)
            check(f"I2 {tag}: cells <= (4c+3)N", cells <= (4 * c + 3) * N, cells)
            check(f"I3 {tag}: probes <= (6c+2)m", ds.m.probes <= (6 * c + 2) * m, [ds.m.probes, m])
            check(f"I4 {tag}: no word overflow", not ds.m.overflow)
            if not ds.bitmap:
                check(f"I5 {tag}: h <= 2c and leaf fits w-1 bits", ds.h <= 2 * c and 1 + ds.K + ds.b * ds.l <= w - 1,
                      {"b": ds.b, "g": ds.g, "h": ds.h})
                check(f"I6 {tag}: pool used <= 4cN", ds.max_used <= 4 * c * N, ds.max_used)
            out[tag] = {"m": m, "probes": ds.m.probes, "probes_per_op": str(Q(ds.m.probes, m)),
                        "bitmap": ds.bitmap, "pool_used": ds.max_used}
    # where does the "for large N" (h <= 2c) of Prop A.1 actually start? (exact scan)
    lastbad = {}
    for c in (1, 2, 3):
        lb = None
        for j in range(4, 4096):  # scan to 4095: thresholds are 569 (c=2), 2092 (c=3)
            for l in range(0, c * j.bit_length() + 1):  # 2^l <= j^c  =>  l <= c*bitlen(j)
                w = j + l
                if (1 << l) > j ** c or (1 << l) <= w:
                    continue  # outside Prop A.1 or bitmap case
                K = ilog2_ceil(w)
                b = (w - K - 2) // l
                if b < 2:
                    lb = j
                    continue
                lg = (1 << (b.bit_length() - 1)).bit_length() - 1
                if -(-l // lg) > 2 * c:
                    lb = j
        lastbad[str(c)] = lb
    out["I7_last_log2N_where_h_le_2c_fails"] = lastbad
    check("I7 Prop A.1 'large N' threshold is finite and explicit for c=1,2,3",
          lastbad == {"1": None, "2": 569, "3": 2092}, lastbad)  # finite, explicit, well inside scan
    return out


# =========================================================================== J
P_J = 1031  # prime > 2^10


def fks_build(keys: list[int], N: int):
    m = N
    for a in range(1, 1 << 10):
        bk: dict[int, list[int]] = {}
        for x in keys:
            bk.setdefault(((a * x) % P_J) % m, []).append(x)
        if sum(len(v) ** 2 for v in bk.values()) <= 4 * N:
            break
    else:
        return None
    layout = [0] * (1 + 3 * m + 4 * N)
    layout[0] = a
    off = 1 + 3 * m
    for i in range(m):
        ks = sorted(bk.get(i, []))
        bi = len(ks)
        if bi == 0:
            continue
        sz = bi * bi
        for ai in range(1, 1 << 10):
            slots = [((ai * x) % P_J) % sz for x in ks]
            if len(set(slots)) == bi:
                break
        else:
            return None
        layout[1 + 3 * i] = ai
        layout[2 + 3 * i] = off
        layout[3 + 3 * i] = bi
        for j in range(sz):
            layout[off + j] = ks[0]
        for x, s in zip(ks, slots):
            layout[off + s] = x
        off += sz
    return layout


def fks_lookup(M: CellMachine, x: int, N: int) -> bool:
    a = M.read(0)
    i = ((a * x) % P_J) % N
    bi = M.read(3 + 3 * i)
    if bi == 0:
        return False
    ai = M.read(1 + 3 * i)
    off = M.read(2 + 3 * i)
    return M.read(off + ((ai * x) % P_J) % (bi * bi)) == x


def section_J() -> dict:
    N, w = 32, 10
    cells = 1 + 3 * N + 4 * N
    M = CellMachine(cells, w)
    keys: list[int] = []
    g = lcg(1514)
    maxp = 0
    wrong = 0
    per_insert = []
    fail_build = False
    while len(keys) < N:
        x = next(g) % (1 << w)
        if x in keys:
            continue
        keys.append(x)
        lay = fks_build(keys, N)
        if lay is None:
            fail_build = True
            break
        before = M.changes
        for c in range(cells):
            if M.mem[c] != lay[c]:
                M.write(c, lay[c])
        per_insert.append(M.changes - before)
        ks = set(keys)
        for y in range(1 << w):
            p0 = M.probes
            wrong += int(fks_lookup(M, y, N) != (y in ks))
            maxp = max(maxp, M.probes - p0)
    check("J0 deterministic FKS build always succeeded", not fail_build)
    check("J1 static FKS: all 1024 lookups correct after every insertion", wrong == 0, wrong)
    check("J2 lookups <= 5 probes worst case (hquery satisfiable with d=5)", maxp <= 5, maxp)
    check("J3 space <= 8N cells (C=8)", cells <= 8 * N, cells)
    check("J4 no word overflow", not M.overflow)
    check("J5 every insertion changed >= 1 cell (trivial lower bound)", min(per_insert) >= 1, min(per_insert))
    total = sum(per_insert)
    check("J6 rebuild-on-insert total changes > N (polynomial insert cost)", total > N, total)
    return {"N": N, "w": w, "cells": cells, "max_lookup_probes": maxp, "total_cell_changes": total,
            "changes_per_insert_max": max(per_insert), "changes_over_N": str(Q(total, N))}


# =========================================================================== K
def phi_le(k: int, w: int, c: int) -> bool:
    """Exact: headroom(2^k, w) <= c  <=>  2^min(k, w-k) <= w^c."""
    return (1 << min(k, w - k)) <= w ** c


def section_K() -> dict:
    out = {}
    k = 64
    regimes = {"short w=k+6": k + 6, "peak w=2k": 2 * k, "long w=2^40": 1 << 40}
    for name, w in regimes.items():
        out[name] = {"Phi<=2": phi_le(k, w, 2), "Phi<=9": phi_le(k, w, 9)}
    check("K1 short end bounded (Phi<=2 at w=k+6)", phi_le(k, k + 6, 2))
    check("K1 peak unbounded-ish (Phi>9 at w=2k, k=64)", not phi_le(k, 2 * k, 9))
    check("K1 long end bounded (Phi<=2 at w=2^40, N=2^64)", phi_le(k, 1 << 40, 2))
    # obs_phi samples: w=2log N -> grows; w=logN+loglogN -> bounded; w=N -> bounded
    grow = [min(kk, 2 * kk - kk) * 1000 // (2 * kk).bit_length() for kk in (2 ** 8, 2 ** 16, 2 ** 32)]
    check("K2 w=2logN: headroom proxy strictly increasing", grow[0] < grow[1] < grow[2], grow)
    check("K2 w=logN+log2logN: Phi<=1 for k=2^8..2^32",
          all(phi_le(kk, kk + kk.bit_length() - 1, 1) for kk in (2 ** 8, 2 ** 16, 2 ** 32)))
    check("K2 w=N (k=2^j bits -> w=2^k): Phi<=1", all(phi_le(kk, 1 << kk, 1) for kk in (16, 32, 64)))
    return out


# =========================================================================== main
def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(Path(__file__).with_name("PORTAL689_CERT.json")))
    args = ap.parse_args()
    t0 = time.perf_counter()
    cert = {
        "portal": "689",
        "paper": "arXiv:2612.15100v1 Constant-Time Dynamic Dictionaries Need Randomness",
        "A_exponents": section_A(),
        "B_depth_zero": section_B(),
        "C_one_probe": section_C(),
        "D_replay": section_D(),
        "E_pinning": section_E(),
        "F_bookkeeping": section_F(),
        "G_endgame": section_G(),
        "H_scale_audit": section_H(),
        "I_short_keys": section_I(),
        "J_fks": section_J(),
        "K_headroom": section_K(),
    }
    failures = [c["name"] for c in CHECKS if not c["ok"]]
    cert.update(checks_total=len(CHECKS), checks=CHECKS, failures=failures,
                failures_count=len(failures), all_checks_passed=not failures)
    data = (json.dumps(cert, sort_keys=True, separators=(",", ":"), default=str) + "\n").encode()
    Path(args.out).write_bytes(data)
    dt = time.perf_counter() - t0
    print(f"checks={len(CHECKS)} failures={len(failures)} all_checks_passed={json.dumps(not failures)}")
    print("cert_sha256=" + hashlib.sha256(data).hexdigest())
    print(f"runtime_s={dt:.2f}")
    if failures:
        raise SystemExit("FAILED: " + "; ".join(failures[:20]))


if __name__ == "__main__":
    main()
