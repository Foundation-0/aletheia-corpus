"""Axis 3: explicit entry-by-entry games and exhaustive independent signs (a,b).

All reported comparisons are exact integers.  Floats occur only inside the
heuristic ascent of part C, whose outputs are re-scored in exact arithmetic.
"""
import importlib.util
import itertools
import multiprocessing
import random
import sys
from fractions import Fraction as Q

HERE = __file__.rsplit("/", 1)[0] if "/" in __file__ else "."


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


V = module("indep_groth_verifier", HERE + "/indep_groth_verifier.py")
req = V.req


def explicit_game(d, N, L, W):
    """Index list, coarse vectors, fine nodes (w, X), from the definitions only."""
    R2 = 4 * N * N
    node = [(L * (R2 - l * l) // (R2 + l * l), L * 4 * N * l // (R2 + l * l)) for l in range(2 * N + 1)]
    dens = [[W * R2 * (R2 - l * l) ** (j - 2) // (R2 + l * l) ** (j - 1) for l in range(2 * N + 1)]
            for j in range(2, d + 1)]
    idx = list(itertools.product((-1, 1), *[[(i, s) for i in range(N) for s in (-1, 1)]] * (d - 1)))

    def build(I, ls):
        x = [I[0]]
        for j, ((_, s), l) in enumerate(zip(I[1:], ls), 2):
            r, u = node[l]
            x = [r * t for t in x] + [s * u * L ** (j - 2)]
        return x
    coarse = [build(I, [2 * i + 1 for i, _ in I[1:]]) for I in idx]
    fine = []
    for I in idx:
        pts = []
        for off in itertools.product((0, 1, 2), repeat=d - 1):
            ls = [2 * i + o for (i, _), o in zip(I[1:], off)]
            w = 1
            for t, (l, o) in enumerate(zip(ls, off)):
                w *= dens[t][l] * (4 if o == 1 else 1)
            pts.append((w, build(I, ls)))
        fine.append(pts)
    return idx, coarse, fine


def matrix_row(args):
    i, fine, a0, a1 = args
    row = []
    for pj in fine:
        m = 0
        for w, x in fine[i]:
            for v, y in pj:
                g = sum(map(int.__mul__, x, y))
                m += w * v * (a0 * g - a1 * g * g * g)
        row.append(m)
    return row


def make_matrix(pool, fine, a0, a1):
    return pool.map(matrix_row, [(i, fine, a0, a1) for i in range(len(fine))], 1)


def part_a(pool, sub, d, N, L, W, c):
    idx, U, fine = explicit_game(d, N, L, W)
    m = len(idx)
    R = L ** (d - 1)
    a0, a1 = c.denominator * R ** 4, c.numerator
    M = make_matrix(pool, fine, a0, a1)
    req(all(M[i][j] == M[j][i] for i in range(m) for j in range(i)), "axis3", "symmetry")
    q = sum(M[i][j] * sum(map(int.__mul__, U[i], U[j])) for i in range(m) for j in range(m))
    wit = sum(M[i][j] * idx[i][-1][1] * idx[j][-1][1] for i in range(m) for j in range(m))
    norm = max([sum(t * t for t in x) for x in U] + [sum(t * t for t in x) for p in fine for _, x in p])
    req(norm <= R * R, "axis3", "norm")
    pts, wts = V.polar_tables(N, L, W, d)
    fq, fw, mass, totals = V.game_values(N, L, W, pts, wts, c.denominator, c.numerator)
    req((q, wit) == (fq, fw), "axis3", "my factorised sums")
    req(mass == sum(w for p in fine for w, _ in p), "axis3", "total weight")
    grid = dict(N=N, L=L, W=W, nodes=[list(p) for p in pts], weights=wts)
    req(sub.contraction(grid, [a0, -a1])[:2] == (q, wit), "axis3", "submitted contraction")
    sub.coordinate_check(grid, [a0, -a1], {"Q": q, "witness": wit})
    step = max(1, m // 32)
    for i in range(0, m, step):
        for j in range(0, m, step):
            req(sub.entry(grid, [a0, -a1], idx[i], idx[j]) == M[i][j], "axis3", "submitted entry")
        req(sub.vector(grid, idx[i]) == U[i], "axis3", "submitted vector")
    print("A  d=%d N=%d m=%-3d L=%.0e: explicit Q, witness, total weight = factorised (exact); |X|<=R"
          % (d, N, m, L))
    return idx, M, wit, c.denominator * R ** 6 * mass ** 2, totals


def all_pairs_literal(M):
    m = len(M)
    signs = list(itertools.product((-1, 1), repeat=m))
    best = sym = None
    for a in signs:
        row = [sum(a[i] * M[i][j] for i in range(m)) for j in range(m)]
        for b in signs:
            v = sum(map(int.__mul__, row, b))
            if best is None or v > best:
                best = v
            if a == b and (sym is None or v > sym):
                sym = v
    return best, sym, len(signs) ** 2


def all_pairs_best_response(M, free):
    """max over a in {+-1}^free (Gray code) and ALL b: max_b a'Mb = |M'a|_1."""
    k, m = len(free), len(M[0])
    a = [1] * k
    row = [sum(free[i][j] for i in range(k)) for j in range(m)]
    best = None
    for g in range(1 << k):
        if g:
            i = (g & -g).bit_length() - 1
            a[i] = -a[i]
            f = 2 * a[i]
            row = [x + f * y for x, y in zip(row, free[i])]
        v = sum(map(abs, row))
        if best is None or v > best:
            best, arg = v, list(a)
    return best, arg


def symmetric_max(M):
    m = len(M)
    a = [1] * m
    row = [sum(M[i][j] for i in range(m)) for j in range(m)]
    val = best = sum(row)
    for g in range(1, 1 << m):
        i = (g & -g).bit_length() - 1
        val += -4 * a[i] * row[i] + 4 * M[i][i]
        a[i] = -a[i]
        f = 2 * a[i]
        row = [x + f * y for x, y in zip(row, M[i])]
        best = max(best, val)
    return best


def odd_rows(idx, M):
    """Rows of the quotient by the antipodal map (all signs reversed)."""
    pos = {I: i for i, I in enumerate(idx)}
    neg = lambda I: (-I[0],) + tuple((i, -s) for i, s in I[1:])
    half = [i for i, I in enumerate(idx) if I[0] == 1]
    for i, I in enumerate(idx):
        req(all(x == -y for x, y in zip(M[i], M[pos[neg(I)]])), "axis3", "oddness")
    return [[2 * x for x in M[i]] for i in half]


def dec(x, k=9):
    x = Q(x)
    return ("-" if x < 0 else "") + V.digits(abs(x), k)


def bound_for(d, c, dual=None):
    """Sphere bound: certificate U* (d>=4), or the section 3 projection bound at X=0."""
    if dual is not None:
        return V.sphere_bound(d, dual)[1]
    alpha, beta = (1 - 3 * c / (d + 2)) / d, 6 * c / (d * (d + 2) * (d + 4))
    req(alpha >= beta > 0, "axis3", "alpha")
    return V.decagon() * beta + (alpha - beta) * d * V.mean_height(d)[1] ** 2


# --- part C: heuristic attack on larger games ------------------------------
def moments(d, N):
    """Half list (antipodal quotient) of cell moments w, X and X^3 in floats."""
    h2 = 4.0 * N * N
    states = [(1.0, [1.0], {(0, 0, 0): 1.0}, [1.0])]
    cells = []
    for j in range(2, d + 1):
        lst = []
        tot = 0.0
        for i in range(N):
            mom = {}
            for off, mult in ((0, 1), (1, 4), (2, 1)):
                l = 2 * i + off
                r, u = (h2 - l * l) / (h2 + l * l), 4.0 * N * l / (h2 + l * l)
                w = mult * r ** (j - 2) * h2 / (h2 + l * l)
                for p in range(4):
                    for q in range(4 - p):
                        mom[p, q] = mom.get((p, q), 0.0) + w * r ** p * u ** q
            tot += 2 * mom[0, 0]
            lst.append(mom)
        cells.append([{k: v / tot for k, v in mom.items()} for mom in lst])
    # state: moments for all monomials of degree 0..3 in the coordinates so far
    cur = [{(): 1.0, (1,): 1.0, (1, 1): 1.0, (1, 1, 1): 1.0}]
    for j in range(2, d + 1):
        nxt = []
        for st in cur:
            for mom in cells[j - 2]:
                for s in (-1, 1):
                    new = {}
                    for f, v in st.items():
                        for q in range(4 - len(f)):
                            new[f + (j,) * q] = v * mom[len(f), q] * s ** q
                    nxt.append(new)
        cur = nxt
    keys = [k for k in cur[0] if len(k) in (1, 3)]
    mult = {k: (1 if len(k) == 1 else {1: 1, 2: 3, 3: 6}[len(set(k))]) for k in keys}
    return keys, mult, [[st[k] for k in keys] for st in cur]


def calibrate(d, N, c):
    """Float moment model against the exact integer game: witness and total mass."""
    keys, mult, rows = moments(d, N)
    order = list(itertools.product(*[[(i, s) for i in range(N) for s in (-1, 1)]] * (d - 1)))
    m = [0.0] * len(keys)
    for I, r in zip(order, rows):
        m = [x + I[-1][1] * y for x, y in zip(m, r)]
    val = sum(mult[k] * (1.0 if len(k) == 1 else -float(c)) * x * x for k, x in zip(keys, m))
    big = 10 ** 14
    pts, wts = V.polar_tables(N, big, big, d)
    _, wit, mass, _ = V.game_values(N, big, big, pts, wts, c.denominator, c.numerator)
    exact = Q(wit, c.denominator * big ** (6 * (d - 1)) * mass ** 2)
    req(abs(Q(val) - exact) < Q(1, 10 ** 11), "axis3", "calibration %r %r" % (val, float(exact)))
    return exact


def ascend(args):
    d, N, c, seed, starts = args
    keys, mult, rows = moments(d, N)
    wt = [mult[k] * (1.0 if len(k) == 1 else -c) for k in keys]
    rng = random.Random(seed)
    n = len(keys)
    out = []
    for t in range(starts):
        kind = (seed + t) % 4
        g = [rng.gauss(0, 1) for _ in keys]
        if kind == 1:
            g = [x if len(k) == 3 else 0.05 * x for x, k in zip(g, keys)]
        elif kind == 2:
            g = [x if len(k) == 1 else 0.3 * x for x, k in zip(g, keys)]
        elif kind == 3:
            z = rng.randrange(1, d + 1)
            g = [(1.0 if k == (z,) else 0.0) + 0.02 * x for x, k in zip(g, keys)]
        prev, last = None, -1.0
        while True:
            sg = [1.0 if sum(map(float.__mul__, g, r)) >= 0 else -1.0 for r in rows]
            m = [0.0] * n
            for s, r in zip(sg, rows):
                if s > 0:
                    m = [x + y for x, y in zip(m, r)]
                else:
                    m = [x - y for x, y in zip(m, r)]
            # rows carry weight 1 on the half list: 1/2 per copy times 2 antipodal copies
            val = -1.0 if prev is None else sum(w * x * y for w, x, y in zip(wt, m, prev[0]))
            if prev is not None and val <= last + 1e-13:
                break
            last, old, prev = val, prev, (m, sg)
            g = [w * x for w, x in zip(wt, m)]
        diff = sum(1 for x, y in zip(prev[1], old[1]) if x != y) if old else 0
        selfv = [sum(w * x * x for w, x in zip(wt, z[0])) for z in (prev, old)] if old else [0.0]
        out.append((last, diff / len(rows), max(selfv)))
    return out


def part_explicit(pool):
    sub = module("submission", V.SNAP + "verify_grothendieck.py")
    big = 10 ** 14
    for d, N, c, L in ((3, 1, Q(20, 19), 101), (4, 1, V.TABLE[4][0], 101), (4, 2, V.TABLE[4][0], big)):
        part_a(pool, sub, d, N, L, L + 30 if L < 1000 else L, c)
    print("   the last matrix is the full 128 x 128 d=4, N=2 member with the certificate's L and W")


def part_exhaustive(pool):
    sub = module("submission", V.SNAP + "verify_grothendieck.py")
    big = 10 ** 14
    c4, c5, c3 = V.TABLE[4][0], V.TABLE[5][0], Q(20, 19)
    print("B  exhaustive maximum over INDEPENDENT signs (values divided by D)")
    for d, N, c in ((3, 1, c3), (4, 1, c4), (3, 2, c3), (5, 1, c5)):
        idx, M, wit, D, totals = part_a(pool, sub, d, N, big, big, c)
        m = len(idx)
        quo = odd_rows(idx, M)
        top, _ = all_pairs_best_response(M, M if m <= 16 else quo)
        sym = None
        if m <= 16:
            top2, _ = all_pairs_best_response(M, quo)
            req(top == top2, "axis3", "antipodal quotient")
            sym = symmetric_max(M)
        if m == 8:
            lit, lsym, count = all_pairs_literal(M)
            req((lit, lsym) == (top, sym) and count == 65536, "axis3", "literal enumeration")
            print("   (m=8: all 65536 pairs also enumerated literally, same maxima)")
        ub = bound_for(d, c, V.load(d)["dual"] if d > 3 else None)
        err = V.transfer_error(d, N, big, big, totals, c)
        req(top <= D * (ub + err), "axis3", "UPPER BOUND VIOLATED")
        req(top >= wit > 0, "axis3", "witness")
        print("   d=%d N=%d m=%d: max_(a,b)=%s  max_(a=b)=%s  witness=%s  U*=%s  U*+E_grid=%s  dominated;"
              " max_(a,b) <= U* alone: %s"
              % (d, N, m, dec(Q(top, D)), dec(Q(sym, D)) if sym is not None else "n/a",
                 dec(Q(wit, D)), dec(ub), dec(ub + err), top <= D * ub))
        if sym is not None:
            print("      asymmetric maximum exceeds symmetric maximum: %s" % (top > sym))
    # Non-vacuity: same grid, larger cubic weight, where the kernel is far from PSD.
    idx, U, fine = explicit_game(3, 1, big, big)
    R = big ** 2
    seen = False
    for c in (Q(6, 5), Q(3, 2), Q(2), Q(5)):
        M = make_matrix(pool, fine, c.denominator * R ** 4, c.numerator)
        lit, lsym, _ = all_pairs_literal(M)
        req(lit >= lsym, "axis3", "order")
        seen = seen or lit > lsym
        print("   control d=3 N=1 c=%s: max_(a,b) > max_(a=b) is %s" % (c, lit > lsym))
    req(seen, "axis3", "control never asymmetric")


CASES = ((4, 6, 4), (5, 3, 4), (6, 2, 6))


def part_ascent(pool):
    print("C  hostile alternating ascent, normalised by D (sign-of-cubic best responses)")
    jobs = [(d, N, float(V.TABLE[d][0]), 1000 * d + s, k) for d, N, k in CASES for s in range(12)]
    res = pool.map(ascend, jobs, 1)
    for d, N, _ in CASES:
        exact = calibrate(d, N, V.TABLE[d][0])
        got = [r for j, rs in zip(jobs, res) if j[0] == d for r in rs]
        ub = V.sphere_bound(d, V.load(d)["dual"])[1]
        top = max(got)
        asym = [g for g in got if g[0] > g[2] + 1e-10]
        print("   d=%d N=%d m=%d: %d ascents, best %.7f, hemisphere witness %s, U*=%s; best point has a=b: %s;"
              " limits strictly above their own a=b scores: %d (best %s)"
              % (d, N, 2 * (2 * N) ** (d - 1), len(got), top[0], dec(exact, 7), dec(ub, 7),
                 top[0] <= top[2] + 1e-10, len(asym), "%.7f" % max(g[0] for g in asym) if asym else "-"))
        pts, wts = V.polar_tables(N, 10 ** 14, 10 ** 14, d)
        c = V.TABLE[d][0]
        tot = V.game_values(N, 10 ** 14, 10 ** 14, pts, wts, c.denominator, c.numerator)[3]
        err = V.transfer_error(d, N, 10 ** 14, 10 ** 14, tot, c)
        # U* bounds the sphere score; on a coarse grid only U*+E_grid is claimed.
        req(Q(top[0]) <= ub + err, "axis3", "ascent beats U*+E_grid")
        print("      best <= U*: %s; best <= U*+E_grid=%s: True; best minus witness %.2e vs certified gap U*-L_c %.2e"
              % (Q(top[0]) <= ub, dec(ub + err, 4), top[0] - float(exact),
                 float(ub - hemisphere(d)[0])))


def hemisphere(d):
    """Enclosure of L_c, the exact sphere score of a=b=sign(x_d)."""
    lo, hi = V.mean_height(d)
    f = 1 - V.TABLE[d][0] * Q(3 * d + 1, (d + 1) ** 2)
    return lo ** 2 * f, hi ** 2 * f


def transfer_case(job):
    d, N = job
    big, c = 10 ** 14, V.TABLE[d][0]
    pts, wts = V.polar_tables(N, big, big, d)
    _, wit, mass, tot = V.game_values(N, big, big, pts, wts, c.denominator, c.numerator)
    val = Q(wit, c.denominator * big ** (6 * (d - 1)) * mass ** 2)
    err = V.transfer_error(d, N, big, big, tot, c)
    lo, hi = hemisphere(d)
    gap = max(abs(val - lo), abs(val - hi))
    req(gap <= err, "axis3", "TRANSFER LEMMA VIOLATED d=%d N=%d" % (d, N))
    return d, N, val, gap, err


def part_transfer(pool):
    print("D  exact test of the transfer lemma on a=b=sign(x_d): |witness/D - L_c| <= E_grid(N)")
    jobs = [(d, N) for d in V.ORDERS for N in (2, 8, 64, 2048)]
    for d, N, val, gap, err in pool.map(transfer_case, jobs, 1):
        print("   d=%d N=%-4d witness/D=%s |diff|=%.3e E_grid=%.3e holds" % (d, N, dec(val, 10), float(gap), float(err)))


PARTS = {"A": part_explicit, "B": part_exhaustive, "C": part_ascent, "D": part_transfer}


def main():
    names = sys.argv[1:] or sorted(PARTS)
    with multiprocessing.get_context("fork").Pool(6) as pool:
        for name in names:
            PARTS[name](pool)
    print("AXIS 3 CHECKS PASSED (%s)" % "".join(names))


if __name__ == "__main__":
    main()
