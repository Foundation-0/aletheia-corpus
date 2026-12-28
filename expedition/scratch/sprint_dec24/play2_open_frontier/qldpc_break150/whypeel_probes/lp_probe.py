#!/usr/bin/env python3
"""Probe 1 (SOP-27): lifted-product quotients of the 13^i-mod-41 cyclic-layered
protograph behind the delivered [[1344800,3362,300]] / [[1344800,3200,280]] codes.

Bare operators
--------------
R = F_2[t]/(t^L - 1); elements are int bitmasks (bit s = coefficient of t^s).
Protograph P (ell x ell) over R:
    P[i][(i+1) % ell] ^= 1                      (layer coupling, monomial t^0)
    P[i][i]          ^= t^a + t^-a (+ 1 if e)   a = g^i mod L
For ell=20, L=41, g=13 this is EXACTLY the delivered factor: the binary
expansion E(P) reproduces deliverable/src/product.py's 820x820 matrix F
(row (i,ru) has bits at layer i+1 pos ru and layer i pos ru+-a_i (+ru)).

Lifted product (square case, A, B ell x ell over R):
    H_X = [A (x) I | I (x) B]     (ell^2 x 2 ell^2 over R)
    H_Z = [I (x) B^T | A^T (x) I]
Binary expansion convention E(M)[(r,ru),(c,rv)] = [t^(ru-rv)] M[r][c]
(row-minus-column). E is a ring homomorphism and E(M)^T = E(M^dagger) with
M^dagger = transpose + involution (t -> t^-1). All protograph entries are
involution-invariant, and for (A,B) = (P,P) or (P,P^T) one checks
H_X H_Z^dagger = A (x) B^daggerT + A^daggerT (x) B = 0 over R, hence
E(H_X) E(H_Z)^T = 0 over F_2. Commutation is additionally verified
numerically on every instance below.

n = 2 ell^2 L. The delivered code is the DOUBLE expansion
HGP(E(P), E(P)^T) with n = 2 (ell L)^2 = 1344800; the single-expansion LP
is its diagonal Z_L quotient (ell=20, L=41 gives n = 32800, out of the
n <= 4000 probe scope). HGP controls (double expansion, same protograph)
are computed whenever 2 (ell L)^2 <= 4000.

Distance: only UPPER bounds are computational here (explicit verified
logicals). Logical candidates: any c in ker E(A) gives the cycle
(c (x) e_l, 0) of weight wt(c); any c in ker E(B) gives (0, e_i (x) c).
Non-membership in the stabilizer rowspace is tested by exact rank.
Lower bounds are NOT certified by this probe (labeled d_lower=none).

Usage: python3 -I -B lp_probe.py [budget_seconds] [out.jsonl]
Resumes: instances already present in out.jsonl are skipped.
"""
import json
import os
import sys
import time
import random


def rotl(x, s, L, mask):
    s %= L
    if s == 0:
        return x
    return ((x << s) | (x >> (L - s))) & mask


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def protograph(ell, L, g, e):
    P = [[0] * ell for _ in range(ell)]
    for i in range(ell):
        P[i][(i + 1) % ell] ^= 1
        a = pow(g, i, L)
        P[i][i] ^= (1 << a) | (1 << ((-a) % L))
        if e:
            P[i][i] ^= 1
    return P


def transpose_P(P, ell):
    return [[P[j][i] for j in range(ell)] for i in range(ell)]


def expand_factor(P, ell, L):
    """E(P): ell*L x ell*L, rows as ints. Row (i,ru): bit at col (j,(ru-s)%L)
    for s in bits(P[i][j]). Matches product.py's factor for ell=20,L=41,g=13."""
    rows = []
    for i in range(ell):
        for ru in range(L):
            r = 0
            for j in range(ell):
                p = P[i][j]
                if p:
                    base = j * L
                    for s in bits(p):
                        r |= 1 << (base + (ru - s) % L)
            rows.append(r)
    return rows


def build_lp(P, Bm, ell, L):
    """Binary H_X, H_Z of LP(A=P, B=Bm) over F_2[Z_L]. n = 2 ell^2 L.
    Row/col indexing: R-row (i,k) -> binary rows (i*ell+k)*L+ru;
    group1 col (j,l) -> (j*ell+l)*L+rv; group2 col (i',k') -> off2+(i'*ell+k')*L+rv."""
    s2 = ell * ell
    n = 2 * s2 * L
    off2 = s2 * L
    HX = [0] * (s2 * L)
    HZ = [0] * (s2 * L)
    for i in range(ell):
        Pi = P[i]
        for k in range(ell):
            Bk = Bm[k]
            rowbase = (i * ell + k) * L
            for ru in range(L):
                rX = 0
                rZ = 0
                for j in range(ell):
                    p = Pi[j]
                    if p:
                        base = (j * ell + k) * L
                        for s in bits(p):
                            rX |= 1 << (base + (ru - s) % L)
                for k2 in range(ell):
                    p = Bk[k2]
                    if p:
                        base = off2 + (i * ell + k2) * L
                        for s in bits(p):
                            rX |= 1 << (base + (ru - s) % L)
                # H_Z row (a,b) = (i,k): group1 entry B^T[b][l]=Bm[l][k] at j==a;
                # group2 entry A^T[a][i2]=P[i2][a] at k'==b.
                for l in range(ell):
                    p = Bm[l][k]
                    if p:
                        base = (i * ell + l) * L
                        for s in bits(p):
                            rZ |= 1 << (base + (ru - s) % L)
                for i2 in range(ell):
                    p = P[i2][i]
                    if p:
                        base = off2 + (i2 * ell + k) * L
                        for s in bits(p):
                            rZ |= 1 << (base + (ru - s) % L)
                HX[rowbase + ru] = rX
                HZ[rowbase + ru] = rZ
    return HX, HZ, n


def build_hgp(F, m):
    """HGP(F, F^T) for square m x m binary F (rows as ints). n = 2 m^2.
    H_X = [F (x) I | I (x) F], H_Z = [I (x) F^T | F^T (x) I]."""
    n = 2 * m * m
    off2 = m * m
    HX = [0] * (m * m)
    HZ = [0] * (m * m)
    Fcols = [0] * m  # Fcols[x] = column x of F as row-mask over rows
    for a in range(m):
        for x in bits(F[a]):
            Fcols[x] |= 1 << a
    for a in range(m):
        Fa = F[a]
        for b in range(m):
            rX = 0
            rZ = 0
            fb = F[b]
            for x in bits(Fa):
                rX |= 1 << (x * m + b)          # group1 (x,y=b)
            for v in bits(fb):
                rX |= 1 << (off2 + a * m + v)   # group2 (u=a,v)
            # H_Z row (p,q)=(a,b): group1 x==p=a, entry F^T[q][y]=F[y][q]
            # -> for y with F[y] containing bit q=b: col a*m+y
            for y in range(m):
                if (F[y] >> b) & 1:
                    rZ |= 1 << (a * m + y)
            # group2 v==q=b, entry F^T[p][u]=F[u][p=a]: for u with F[u] bit a
            for u in range(m):
                if (F[u] >> a) & 1:
                    rZ |= 1 << (off2 + u * m + b)
            HX[a * m + b] = rX
            HZ[a * m + b] = rZ
    return HX, HZ, n


def eliminate(rows):
    pivots = {}
    for value in rows:
        while value:
            q = value.bit_length() - 1
            p = pivots.get(q)
            if p is None:
                pivots[q] = value
                break
            value ^= p
    return pivots


def kernel_basis(rows, ncols):
    """Basis of {v : rows . v = 0} as list of ints (ncols bits).
    Uses fully-reduced pivots: for free column c, v = e_c + sum_q p_q[c] e_q."""
    pivots = eliminate(rows)
    for q in sorted(pivots):
        pq = pivots[q]
        for q2 in sorted(pivots):
            if q2 > q and (pivots[q2] >> q) & 1:
                pivots[q2] ^= pq
    pivot_cols = set(pivots)
    basis = []
    for c in range(ncols):
        if c in pivot_cols:
            continue
        v = 1 << c
        for q in sorted(pivots):
            if (pivots[q] >> c) & 1:
                v |= 1 << q
        for r in rows:
            if (r & v).bit_count() % 2:
                raise AssertionError("kernel basis vector failed verification")
        basis.append(v)
    return basis


def commutation_ok(HX, HZ, n):
    inc = [0] * n
    for ri, row in enumerate(HZ):
        b = 1 << ri
        for q in bits(row):
            inc[q] |= b
    for row in HX:
        s = 0
        for q in bits(row):
            s ^= inc[q]
        if s:
            return False
    return True


def min_weight_in_kernel(basis, ncols, deadline, rng, cap_enum=17):
    """Best (lowest-weight) nonzero word in span(basis). Exact enumeration if
    dim <= cap_enum, else randomized + greedy descent. Returns (word, weight, exact)."""
    K = len(basis)
    if K == 0:
        return 0, 0, True
    if K <= cap_enum and (1 << K) * max(1, ncols // 64) <= 4_000_000:
        best = 0
        bestw = ncols + 1
        words = [0]
        for b in basis:
            words += [w ^ b for w in words]
        for w in words:
            if w:
                wc = w.bit_count()
                if wc < bestw:
                    bestw, best = wc, w
        return best, bestw, True
    # randomized
    best = 0
    bestw = ncols + 1
    trials = 0
    while time.time() < deadline and trials < 20000:
        trials += 1
        v = 0
        for b in basis:
            if rng.getrandbits(1):
                v ^= b
        if not v:
            continue
        # greedy bit-flip descent over basis inclusion
        improved = True
        while improved and time.time() < deadline:
            improved = False
            for b in basis:
                u = v ^ b
                if u and u.bit_count() < v.bit_count():
                    v = u
                    improved = True
        if v.bit_count() < bestw:
            bestw, best = v.bit_count(), v
    return best, bestw, False


def spread_group1(c, ell, L, l0):
    """Place factor word c (cols (j,rv)=j*L+rv) on LP group1 at l=l0:
    col (j,l0,rv) = (j*ell+l0)*L+rv."""
    mask = (1 << L) - 1
    v = 0
    for j in range(ell):
        v |= ((c >> (j * L)) & mask) << ((j * ell + l0) * L)
    return v


def spread_group2(c, ell, L, i0, off2):
    """Place factor word c (cols (k,rv)=k*L+rv) on LP group2 at i=i0:
    col (i0,k,rv) = off2+(i0*ell+k)*L+rv."""
    mask = (1 << L) - 1
    v = 0
    for k in range(ell):
        v |= ((c >> (k * L)) & mask) << (off2 + (i0 * ell + k) * L)
    return v


def syndrome_of(v, inc):
    s = 0
    while v:
        b = v & -v
        s ^= inc[b.bit_length() - 1]
        v ^= b
    return s


def row_incidence(rows, n):
    inc = [0] * n
    for ri, row in enumerate(rows):
        b = 1 << ri
        for q in bits(row):
            inc[q] |= b
    return inc


def flip_descent(v, stab_rows, deadline, rng, max_sweeps=200):
    """Greedy stabilizer-flip descent for a cycle v (stab_rows preserve kernel)."""
    wt = v.bit_count()
    sweeps = 0
    while time.time() < deadline and sweeps < max_sweeps:
        sweeps += 1
        best = None
        for row in stab_rows:
            ov = (v & row).bit_count()
            if 2 * ov > row.bit_count():
                u = v ^ row
                if best is None or u.bit_count() < best.bit_count():
                    best = u
        if best is None or best.bit_count() >= wt:
            break
        v = best
        wt = v.bit_count()
    return v


def run_lp(ell, L, g, e, use_transpose, deadline, rng):
    t0 = time.time()
    P = protograph(ell, L, g, e)
    Bm = transpose_P(P, ell) if use_transpose else P
    HX, HZ, n = build_lp(P, Bm, ell, L)
    rec = dict(kind="LP", ell=ell, L=L, g=g, e=e, B="P^T" if use_transpose else "P", n=n)
    if time.time() > deadline:
        rec["status"] = "skipped_build_timeout"
        return rec
    ok = commutation_ok(HX, HZ, n)
    rec["commutation_ok"] = ok
    if not ok:
        rec["status"] = "COMMUTATION_FAILED"
        return rec
    rX = len(eliminate(HX))
    rZ = len(eliminate(HZ))
    rec["rank_X"] = rX
    rec["rank_Z"] = rZ
    rec["k"] = n - rX - rZ
    rec["w_X"] = max(r.bit_count() for r in HX)
    rec["w_Z"] = max(r.bit_count() for r in HZ)
    # factor kernels
    FA = expand_factor(P, ell, L)
    FB = expand_factor(Bm, ell, L)
    m = ell * L
    kA = kernel_basis(FA, m)
    kB = kernel_basis(FB, m)
    rec["kerA_dim"] = len(kA)
    rec["kerB_dim"] = len(kB)
    cA, wA, exA = min_weight_in_kernel(kA, m, min(deadline, t0 + 8), rng)
    cB, wB, exB = min_weight_in_kernel(kB, m, min(deadline, t0 + 8), rng)
    rec["kerA_minwt"] = wA
    rec["kerA_minwt_exact"] = exA
    rec["kerB_minwt"] = wB
    rec["kerB_minwt_exact"] = exB
    # logical candidates + membership tests. A verified logical of weight w
    # gives d <= w, hence score <= k w^2 / n (refutes Break-65/150 if < threshold).
    # An unverified candidate proves nothing in either direction.
    incX = row_incidence(HX, n)
    d_up = None
    cands = []
    if cA:
        cands.append(("A", spread_group1(cA, ell, L, 0), wA))
        if exA and len(kA) > 0:
            # second-lightest exact kernel word, if enumeration was exact
            words = [0]
            for b in kA:
                words += [x ^ b for x in words]
            ws = sorted((x.bit_count(), x) for x in words if x)
            if len(ws) > 1 and ws[1][0] > wA:
                cands.append(("A2", spread_group1(ws[1][1], ell, L, 0), ws[1][0]))
    if cB:
        cands.append(("B", spread_group2(cB, ell, L, 0, (ell * ell) * L), wB))
    cands.sort(key=lambda t: t[2])
    ceiling = rec["k"] * (min(wA or 10**9, wB or 10**9)) ** 2 / n
    rec["score_ceiling_unverified"] = round(ceiling, 3)
    for tag, v, wc in cands[:3]:
        if time.time() > deadline:
            break
        if d_up is not None and wc >= d_up:
            continue
        if syndrome_of(v, incX) != 0:
            rec[f"cand_{tag}_syndrome"] = "NONZERO (construction error)"
            continue
        aug = len(eliminate(HZ + [v]))
        if aug > rZ:
            v2 = flip_descent(v, HZ, min(deadline, time.time() + 10), rng)
            if v2.bit_count() < wc and syndrome_of(v2, incX) == 0 and \
                    len(eliminate(HZ + [v2])) > rZ:
                v, wc = v2, v2.bit_count()
            d_up = wc if d_up is None else min(d_up, wc)
            rec[f"logical_{tag}_weight"] = wc
        else:
            rec[f"cand_{tag}_weight"] = wc
            rec[f"cand_{tag}_is_stabilizer"] = True
    rec["d_upper_verified"] = d_up
    rec["d_lower"] = "none (not certified by this probe)"
    if d_up is not None:
        rec["score_at_d_upper"] = round(rec["k"] * d_up * d_up / n, 3)
        rec["score_upper_bound"] = round(rec["k"] * d_up * d_up / n, 3)
    rec["secs"] = round(time.time() - t0, 2)
    rec["status"] = "ok"
    return rec


def run_hgp(ell, L, g, e, deadline, rng):
    t0 = time.time()
    P = protograph(ell, L, g, e)
    F = expand_factor(P, ell, L)
    m = ell * L
    HX, HZ, n = build_hgp(F, m)
    rec = dict(kind="HGP_control", ell=ell, L=L, g=g, e=e, n=n)
    if time.time() > deadline:
        rec["status"] = "skipped_build_timeout"
        return rec
    ok = commutation_ok(HX, HZ, n)
    rec["commutation_ok"] = ok
    if not ok:
        rec["status"] = "COMMUTATION_FAILED"
        return rec
    rX = len(eliminate(HX))
    rZ = len(eliminate(HZ))
    rec["rank_X"] = rX
    rec["rank_Z"] = rZ
    rec["k"] = n - rX - rZ
    rec["w_X"] = max(r.bit_count() for r in HX)
    rec["w_Z"] = max(r.bit_count() for r in HZ)
    kF = kernel_basis(F, m)
    rec["kerF_dim"] = len(kF)
    cF, wF, exF = min_weight_in_kernel(kF, m, min(deadline, t0 + 8), rng)
    rec["kerF_minwt"] = wF
    rec["kerF_minwt_exact"] = exF
    # HGP logical (c e_j^T, 0): group1 cols (x,y)=x*m+y, U[x][y]=c[x] delta_{y,j0}
    d_up = None
    if cF and time.time() < deadline:
        j0 = next(iter(bits(cF)))
        v = 0
        for x in bits(cF):
            v |= 1 << (x * m + j0)
        incX = row_incidence(HX, n)
        if syndrome_of(v, incX) == 0:
            if len(eliminate(HZ + [v])) > rZ:
                d_up = v.bit_count()
                rec["logical_weight"] = d_up
    rec["d_upper_verified"] = d_up
    rec["d_lower"] = "none (not certified by this probe)"
    if d_up:
        rec["score_at_d_upper"] = round(rec["k"] * d_up * d_up / n, 3)
    rec["secs"] = round(time.time() - t0, 2)
    rec["status"] = "ok"
    return rec


def pick_g(ell, L):
    if L <= 2:
        return 1
    cands = [g for g in range(2, L) if pow(g, ell, L) in (1, L - 1)]
    if L == 41:
        # the delivered multiplier first
        if 13 in cands:
            return 13
        return 13
    if cands:
        return cands[0]
    return 2


def grid():
    instances = []
    # controls: full quotients of the delivered ell=20 protograph
    for L in (1, 2):
        for e in (0, 1):
            instances.append(("LP", 20, L, pick_g(20, L), e, False))
    # n <= 1600 (ell^2 L <= 800), odd L
    small = [(16, 3), (14, 3), (12, 5), (11, 5), (10, 5), (10, 7), (9, 7),
             (8, 7), (8, 11), (7, 13), (6, 17), (6, 19), (5, 29), (5, 31),
             (4, 41), (4, 43)]
    for ell, L in small:
        for e in (0, 1):
            instances.append(("LP", ell, L, pick_g(ell, L), e, False))
            instances.append(("LP", ell, L, pick_g(ell, L), e, True))
    # 1600 < n <= 4000 (800 < ell^2 L <= 2000)
    mid = [(20, 3), (20, 5), (16, 5), (12, 7), (12, 11), (10, 13), (10, 17),
           (10, 19), (9, 13), (9, 17), (9, 19), (8, 13), (8, 17), (8, 19),
           (8, 23), (8, 29), (8, 31), (7, 17), (7, 19), (7, 23), (7, 29),
           (7, 31), (7, 37), (7, 41), (6, 23), (6, 29), (6, 31), (6, 37),
           (6, 41), (5, 37), (5, 41), (5, 43), (4, 47), (4, 61), (4, 83),
           (4, 109), (4, 125)]
    for ell, L in mid:
        for e in (0, 1):
            instances.append(("LP", ell, L, pick_g(ell, L), e, False))
    # HGP controls (double expansion, same protograph), 2(ell L)^2 <= 4000
    hgp = [(20, 2), (16, 2), (11, 3), (13, 3), (9, 4), (10, 4), (7, 6),
           (6, 7), (8, 5), (5, 8), (4, 11), (3, 13)]
    for ell, L in hgp:
        for e in (0, 1):
            instances.append(("HGP", ell, L, pick_g(ell, L), e, False))
    # order by n
    def nkey(it):
        kind, ell, L, g, e, tr = it
        return 2 * ell * ell * L if kind == "LP" else 2 * (ell * L) ** 2
    instances.sort(key=nkey)
    return instances


def main():
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 240.0
    out = sys.argv[2] if len(sys.argv) > 2 else "lp_probe_results.jsonl"
    t0 = time.time()
    deadline = t0 + budget
    rng = random.Random(20261228)
    done = set()
    if os.path.exists(out):
        with open(out) as f:
            for line in f:
                try:
                    r = json.loads(line)
                    done.add((r.get("kind"), r.get("ell"), r.get("L"), r.get("g"),
                              r.get("e"), r.get("B")))
                except Exception:
                    pass
    fout = open(out, "a")
    count = 0
    for kind, ell, L, g, e, tr in grid():
        key = (kind, ell, L, g, e, "P^T" if tr else "P")
        if key in done:
            continue
        if time.time() > deadline:
            print(f"budget exhausted after {count} new instances", flush=True)
            break
        # per-instance soft deadline: leave time for the rest
        remaining = deadline - time.time()
        inst_deadline = time.time() + min(30.0, max(5.0, remaining * 0.5))
        if kind == "LP":
            rec = run_lp(ell, L, g, e, tr, inst_deadline, rng)
        else:
            rec = run_hgp(ell, L, g, e, inst_deadline, rng)
        fout.write(json.dumps(rec) + "\n")
        fout.flush()
        count += 1
        print(json.dumps({k: rec.get(k) for k in
                          ("kind", "ell", "L", "g", "e", "B", "n", "k", "w_X", "w_Z",
                           "kerA_dim", "kerA_minwt", "kerB_dim", "kerB_minwt",
                           "kerF_dim", "kerF_minwt", "d_upper_verified",
                           "score_at_d_upper", "score_ceiling_unverified",
                           "commutation_ok", "status", "secs")}), flush=True)
    fout.close()
    print(f"total new instances: {count}, elapsed {time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
