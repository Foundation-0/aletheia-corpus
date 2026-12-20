#!/usr/bin/env python3
"""Track A step 2 (v3): infrastructure doubling on the principal cycle of disc 4D.

Exact integer column-HNF for Z^2 lattices; element-based composition.
  - cycle position n <-> principal ideal a_n = [Q[n], P[n]+sqrt(D)] = (gamma_{n-1}).
  - composition: a_i * a_j = (gamma_{i-1} * gamma_{j-1}); product element eta;
    ideal (eta) HNF (A,B,C), content c = gcd(A,B,C) = C; primitive part
    [A/c, B/c + sqrt(D)] -> form (A/c, 2B/c, ((B/c)^2-D)/(A/c)).
  - reduction: generalized CF of root xi = (-B/c + sqrt(D))/(A/c) until a state
    matches a principal-cycle state (up to sign).
  - doubling: pos(reduce(a_i^2)) vs 2i mod L; addition: pos(reduce(a_i*a_1)) vs i+1 mod L.
"""
import math
from trackA_step1_cf import cf_sqrt

def xgcd(a, b):
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        old_r, old_s, old_t = -old_r, -old_s, -old_t
    return old_r, old_s, old_t

def hnf2(gens):
    """Exact column HNF of the Z^2 lattice spanned by gens (list of (x,y)).
    Returns (A, B, C): basis (A,0), (B,C) with A>=0, C>=0, 0<=B<A if A>0.
    Rank-1 lattices return A=0 (basis (B,C)) or C=0 (basis (A,0))."""
    cols = [[g[0], g[1]] for g in gens if g != (0, 0)]
    if not cols:
        return 0, 0, 0
    n = len(cols)
    # Step 1: reduce row 2 (y) to at most one nonzero entry
    while True:
        nz = [j for j in range(n) if cols[j][1] != 0]
        if len(nz) <= 1:
            break
        j, k = nz[0], nz[1]
        yj, yk = cols[j][1], cols[k][1]
        g, s, t = xgcd(yj, yk)
        cj, ck = cols[j], cols[k]
        # unimodular transform: det = -1
        newj = [s * cj[0] + t * ck[0], g]
        newk = [(yk // g) * cj[0] - (yj // g) * ck[0], (yk // g) * cj[1] - (yj // g) * ck[1]]
        assert newk[1] == 0
        cols[j] = newj
        cols[k] = newk
    # Step 2: among y==0 columns, reduce row 1 (x) to at most one nonzero
    while True:
        nz = [j for j in range(n) if cols[j][1] == 0 and cols[j][0] != 0]
        if len(nz) <= 1:
            break
        j, k = nz[0], nz[1]
        xj, xk = cols[j][0], cols[k][0]
        g, s, t = xgcd(xj, xk)
        cj, ck = cols[j], cols[k]
        newj = [s * cj[0] + t * ck[0], 0]
        newk = [(xk // g) * cj[0] - (xj // g) * ck[0], 0]
        assert newj[0] == g and newk[0] == 0
        cols[j] = newj
        cols[k] = newk
    # extract
    ycol = None
    xcol = None
    for c in cols:
        if c[1] != 0:
            ycol = c
        elif c[0] != 0:
            xcol = c
    A = abs(xcol[0]) if xcol else 0
    if ycol is None:
        return A, 0, 0
    C = abs(ycol[1])
    B = ycol[0]
    if ycol[1] < 0:
        B = -B
    if A > 0:
        B = B % A
    return A, B, C

def elem_mul(D, e1, e2):
    x1, y1 = e1
    x2, y2 = e2
    return (x1 * x2 + D * y1 * y2, x1 * y2 + y1 * x2)

def principal_ideal_hnf(D, eta):
    x, y = eta
    return hnf2([(x, y), (y * D, x)])

def build_cycle(D):
    d = cf_sqrt(D)
    L = d["L"]
    P, Q = d["P"], d["Q"]
    cycle = {}
    for n in range(L):
        cycle[(P[n], Q[n])] = n
        cycle[(-P[n], -Q[n])] = n
    return d, cycle

def convergent_elem(d, n):
    return (d["p"][n + 1], d["q"][n + 1])

def verify_ideal_correspondence(D, d):
    L = d["L"]
    for n in range(L):
        gamma = convergent_elem(d, n - 1)
        A, B, C = principal_ideal_hnf(D, gamma)
        c = math.gcd(math.gcd(A, B), C)
        if not (c == C and C > 0):
            return False, n, ("content", A, B, C)
        Ap, Bp = A // c, B // c
        if Ap != d["Q"][n] or (Bp - d["P"][n]) % Ap != 0:
            return False, n, ("mismatch", Ap, Bp, d["Q"][n], d["P"][n])
    return True, None, None

def gen_cf_states(D, P, Q, max_steps=200000):
    a0 = math.isqrt(D)
    states = []
    Pn, Qn = P, Q
    for _ in range(max_steps):
        states.append((Pn, Qn))
        an = (Pn + a0) // Qn
        Pn = an * Qn - Pn
        Qn = (D - Pn * Pn) // Qn
        if Qn == 0:
            break
    return states

def reduce_position(D, eta, cycle):
    A, B, C = principal_ideal_hnf(D, eta)
    c = math.gcd(math.gcd(A, B), C)
    assert c == C and C > 0, f"bad content A={A} B={B} C={C}"
    Ap, Bp = A // c, B // c
    assert (Bp * Bp - D) % Ap == 0, "primitive part not an ideal"
    states = gen_cf_states(D, -Bp, Ap)
    for idx, st in enumerate(states):
        for cand in (st, (st[0], -st[1]), (-st[0], st[1]), (-st[0], -st[1])):
            if cand in cycle:
                return cycle[cand], idx, states
    return None, None, states

def circ_err(pos, target, L):
    return min((pos - target) % L, (target - pos) % L)

def test_doubling(D, verbose=False):
    d, cycle = build_cycle(D)
    L = d["L"]
    ok, badn, info = verify_ideal_correspondence(D, d)
    if not ok:
        print(f"D={D}: ideal correspondence FAIL at n={badn}: {info}")
        return None
    errs_sq = []
    errs_add = []
    for i in range(L):
        gi = convergent_elem(d, i - 1)
        eta = elem_mul(D, gi, gi)
        pos, idx, states = reduce_position(D, eta, cycle)
        if pos is None:
            errs_sq.append(None)
            continue
        errs_sq.append(circ_err(pos, (2 * i) % L, L))
        if L > 1:
            g1 = convergent_elem(d, 0)
            eta2 = elem_mul(D, gi, g1)
            pos2, _, _ = reduce_position(D, eta2, cycle)
            if pos2 is not None:
                errs_add.append(circ_err(pos2, (i + 1) % L, L))
            else:
                errs_add.append(None)
    maxerr_sq = max((e for e in errs_sq if e is not None), default=None)
    maxerr_add = max((e for e in errs_add if e is not None), default=None)
    nones = sum(1 for e in errs_sq if e is None) + sum(1 for e in errs_add if e is None)
    if verbose:
        print(f"D={D}: L={L} corr_ok={ok} sq maxerr={maxerr_sq} errs={sorted(set(e for e in errs_sq if e is not None))}"
              + (f" | add1 maxerr={maxerr_add} errs={sorted(set(e for e in errs_add if e is not None))}" if errs_add else "")
              + f" nones={nones}")
    return dict(D=D, L=L, maxerr_sq=maxerr_sq, maxerr_add=maxerr_add, nones=nones)

if __name__ == "__main__":
    print("=== A2v3: infrastructure doubling/addition error (element-based, exact HNF) ===")
    for D in [2, 3, 5, 6, 7, 10, 13, 17, 26, 29, 61, 109, 125, 181, 421, 661, 1021, 3125]:
        test_doubling(D, verbose=True)