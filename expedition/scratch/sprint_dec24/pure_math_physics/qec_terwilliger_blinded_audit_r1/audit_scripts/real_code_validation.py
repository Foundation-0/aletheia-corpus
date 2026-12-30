"""Validate the *reductions* (not the certificates) on genuine codes, exactly.

For actual projectors P (degenerate stabilizer codes, and generic non-stabilizer
rational subspaces of stabilizer codes) we compute g_u = tr(P E_u)/K from state
vectors, build the real moment G_uv = g_u g_v Re tr(rho E_u E_v), orbit-average it,
and check every constraint family used by the dual certificates:
  * Rains D_j (B_j - A_j) equalities below d / inequalities, shadow H_j >= 0,
    purity zeros only where they genuinely hold
  * symmetry of orbit averages under permutations of (a,b,c)
  * R equations  K sum_v G_uv = 2^n g_u^2
  * F (split) equations for every detected output type
  * every compressed PSD block (r,s)
  * the |x_o| envelope used for the margin
Also checks the block polynomial against explicit tensor vectors for n=3,4.
Exact Gaussian-integer / Fraction arithmetic only.
"""

import sys
from fractions import Fraction
from itertools import product
from math import comb, isqrt
from collections import defaultdict

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import auditor_recheck as AR  # auditor's own module (no snapshot code)

ensure = AR.ensure

# ------------------------------------------------ Gaussian integers as (re, im)
def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gconj(a):
    return (a[0], -a[1])


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


IPOW = [(1, 0), (0, 1), (-1, 0), (0, -1)]

# letters: 0=I 1=X 2=Y 3=Z ; single-qubit action on basis |bit>:
# X|b>=|1-b>, Z|b>=(-1)^b|b>, Y|b> = i(-1)^b |1-b>
def apply_letter(l, bit):
    if l == 0:
        return bit, (1, 0)
    if l == 1:
        return 1 - bit, (1, 0)
    if l == 3:
        return bit, ((-1) ** bit, 0)
    return 1 - bit, (0, (-1) ** bit)


def apply_pauli(word, vec, n):
    out = [(0, 0)] * len(vec)
    for idx, amp in enumerate(vec):
        if amp == (0, 0):
            continue
        new = 0
        ph = (1, 0)
        for s in range(n):
            bit = (idx >> (n - 1 - s)) & 1
            nb, f = apply_letter(word[s], bit)
            new |= nb << (n - 1 - s)
            ph = gmul(ph, f)
        out[new] = gadd(out[new], gmul(ph, amp))
    return out


def inner(v, w):
    acc = (0, 0)
    for a, b in zip(v, w):
        if a != (0, 0) and b != (0, 0):
            acc = gadd(acc, gmul(gconj(a), b))
    return acc


def parse_word(s):
    return tuple("IXYZ".index(ch) for ch in s)


# single-qubit products sigma_a sigma_b = i^k sigma_c
def letter_mul(a, b):
    if a == 0:
        return b, 0
    if b == 0:
        return a, 0
    if a == b:
        return 0, 0
    # X=1,Y=2,Z=3 ; XY=iZ, YZ=iX, ZX=iY
    cyc = {(1, 2): 3, (2, 3): 1, (3, 1): 2}
    if (a, b) in cyc:
        return cyc[(a, b)], 1
    return cyc[(b, a)], 3


def word_mul(u, v):
    k = 0
    w = []
    for a, b in zip(u, v):
        c, e = letter_mul(a, b)
        w.append(c)
        k += e
    return tuple(w), k % 4


# ------------------------------------------------ build codes
def code_projector_vectors(n, gens, seeds):
    """Return vectors P_code |x> * 2^m (Gaussian ints) for computational seeds x."""
    vecs = []
    for x in seeds:
        v = [(0, 0)] * (2**n)
        v[x] = (1, 0)
        for g in gens:
            gv = apply_pauli(g, v, n)
            v = [gadd(a, b) for a, b in zip(v, gv)]  # (I+g) v, scale 2
        vecs.append(v)
    return vecs


def combos(vecs, coeffs):
    out = []
    for row in coeffs:
        v = [(0, 0)] * len(vecs[0])
        for c, w in zip(row, vecs):
            if c:
                v = [gadd(a, gmul((c, 0), b)) for a, b in zip(v, w)]
        out.append(v)
    return out


def finv(M):
    """Inverse of a K x K matrix over Q(i) with entries (Fraction, Fraction)."""
    K = len(M)

    def mul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def div(a, b):
        den = b[0] * b[0] + b[1] * b[1]
        return ((a[0] * b[0] + a[1] * b[1]) / den, (a[1] * b[0] - a[0] * b[1]) / den)

    A = [[(Fraction(x[0]), Fraction(x[1])) for x in r] + [(Fraction(int(i == j)), Fraction(0)) for j in range(K)] for i, r in enumerate(M)]
    for c in range(K):
        p = next(r for r in range(c, K) if A[r][c] != (0, 0))
        A[c], A[p] = A[p], A[c]
        pv = A[c][c]
        A[c] = [div(x, pv) for x in A[c]]
        for r in range(K):
            if r != c and A[r][c] != (0, 0):
                f = A[r][c]
                A[r] = [(x[0] - mul(f, y)[0], x[1] - mul(f, y)[1]) for x, y in zip(A[r], A[c])]
    return [r[K:] for r in A]


def expectations(n, V, words):
    """g_u = tr(P E_u)/K with P = V (V^+V)^{-1} V^+ ; returns dict word->Fraction."""
    K = len(V)
    Gm = [[inner(V[i], V[j]) for j in range(K)] for i in range(K)]
    Gi = finv(Gm)
    g = {}
    for w in words:
        EV = [apply_pauli(w, v, n) for v in V]
        Mu = [[inner(V[i], EV[j]) for j in range(K)] for i in range(K)]
        # tr(Gi Mu)
        tr = (Fraction(0), Fraction(0))
        for i in range(K):
            for j in range(K):
                a, b = Gi[i][j], Mu[j][i]
                tr = (tr[0] + a[0] * b[0] - a[1] * b[1], tr[1] + a[0] * b[1] + a[1] * b[0])
        ensure(tr[1] == 0, "expectation not real")
        if tr[0]:
            g[w] = tr[0] / K
    return g, K


def wt(w):
    return sum(1 for l in w if l)


def rel_type(u, v):
    a = b = c = h = 0
    for x, y in zip(u, v):
        if x and not y:
            a += 1
        elif y and not x:
            b += 1
        elif x and y:
            if x == y:
                c += 1
            else:
                h += 1
    return a, b, c, h


def validate(name, n, K_expected, d, g, add_nonneg, purity_ok):
    K = K_expected
    words = list(g)
    V = [comb(n, i) * 3**i for i in range(n + 1)]
    masses = AR.orbit_masses(n)
    # Rains enumerators from definition
    A = [Fraction(0)] * (n + 1)
    for w, val in g.items():
        A[wt(w)] += val * val
    ensure(A[0] == 1 and sum(A) == Fraction(2**n, K), f"{name}: normalization")
    # moment
    sumG = defaultdict(Fraction)
    for u in words:
        for v in words:
            w, k = word_mul(u, v)
            if k % 2:
                continue  # anticommuting -> Re part zero (g real)
            gw = g.get(w, 0)
            if not gw:
                continue
            sign = 1 if k == 0 else -1
            sumG[rel_type(u, v)] += g[u] * g[v] * gw * sign
    xt = {t: sumG.get(t, Fraction(0)) / m for t, m in masses.items()}
    # symmetry under permutations of (a,b,c)
    xs = {}
    for t, val in xt.items():
        key = AR.okey(*t)
        if key in xs:
            ensure(xs[key] == val, f"{name}: orbit symmetry violated at {t}")
        xs[key] = val
    ensure(xs[(0, 0, 0, 0)] == 1, "origin")
    neg = sum(1 for v in xs.values() if v < 0)
    if add_nonneg:
        ensure(neg == 0, f"{name}: stabilizer moment has negative entry")
    # A_i consistency
    for i in range(n + 1):
        ensure(V[i] * xs[(0, 0, i, 0)] == A[i], "A_i lift")
    # envelope
    for (a, b, c, h), val in xs.items():
        ws = sorted([V[a + b + h], V[a + c + h], V[b + c + h]], reverse=True)
        bound = min(Fraction(1), Fraction(2**n, K * isqrt(ws[0] * ws[1])))
        ensure(abs(val) <= bound, f"{name}: envelope violated at {(a,b,c,h)}")
    # LP rows
    mode = "pure" if purity_ok else "all"
    rows, kind = AR.rains_rows(n, K, d, mode)
    for lab, r in rows.items():
        val = sum(c * a for c, a in zip(r, A))
        if kind[lab] == "eq":
            ensure(val == 0, f"{name}: {lab} equality fails ({val})")
        else:
            ensure(val >= 0, f"{name}: {lab} inequality fails ({val})")
    # B_j directly from definition is checked via D rows; also impure row if applicable
    # R equations
    for i in range(1, n + 1):
        lhs = sum(K * m * xs[AR.okey(*t)] for t, m in masses.items() if t[0] + t[2] + t[3] == i)
        ensure(lhs == 2**n * A[i], f"{name}: R{i} fails")
    # F equations (all detected output types, both parities of y)
    nF = 0
    for i in range(1, n + 1):
        for x in range(i + 1):
            for y in range(i - x + 1):
                for t in range(n - i + 1):
                    if not (0 < x + y + t < d):
                        continue
                    lhs = Fraction(0)
                    for (a, b, c, h), m in masses.items():
                        if a + c + h != i:
                            continue
                        cf = AR.gf_agree(a, c, h).get((x, y), 0) * AR.gen(n - i, b, 4)[t]
                        if cf:
                            lhs += K * m * cf * xs[AR.okey(a, b, c, h)]
                    tgt = (i - x - y, t, x, y)
                    rhs = 2**n * masses[tgt] * xs[AR.okey(*tgt)] if y % 2 == 0 else 0
                    ensure(lhs == rhs, f"{name}: F{i}.{x}.{y}.{t} fails")
                    nF += 1
    # PSD blocks
    nB = 0
    for (r, s), P in AR.block_polys(n).items():
        idx = list(range(r + s, n - s + 1))
        pos = {w: q for q, w in enumerate(idx)}
        Mb = [[Fraction(0)] * len(idx) for _ in idx]
        for (a, b, c, h), cf in P.items():
            if h % 2:
                continue
            Mb[pos[a + c + h]][pos[b + c + h]] += cf * xs[AR.okey(a, b, c, h)]
        ensure(all(Mb[p][q] == Mb[q][p] for p in range(len(idx)) for q in range(len(idx))), "block symmetry")
        den = 1
        for row in Mb:
            for v in row:
                den = den * v.denominator // __import__("math").gcd(den, v.denominator)
        AR.ldl_psd([[int(v * den) for v in row] for row in Mb])
        nB += 1
    print(f"  {name}: n={n} K={K} d={d} |supp g|={len(g)} A={[str(a) for a in A]} "
          f"neg_orbits={neg} F_rows={nF} psd_blocks={nB} OK")


def explicit_block_identity(n):
    """Check polynomial coefficients against explicit vectors in (Q^4)^{(x)n}."""
    import itertools
    letters = range(4)
    pairs_type = {}
    words = list(itertools.product(letters, repeat=n))
    for u in words:
        for v in words:
            pairs_type[(u, v)] = rel_type(u, v)
    contrast = [0, 1, -1, 0]
    e0 = [1, 0, 0, 0]
    ep = [0, 1, 1, 1]
    checked = 0
    for (r, s), P in AR.block_polys(n).items():
        f = n - r - 2 * s
        scale = 2**r * 6**s
        # site layout: first r contrast, then s pairs, then f free
        def vec_val(u, layer):
            val = 1
            for q in range(r):
                val *= contrast[u[q]]
                if not val:
                    return 0
            for q in range(s):
                x, y = u[r + 2 * q], u[r + 2 * q + 1]
                val *= e0[x] * ep[y] - ep[x] * e0[y]
                if not val:
                    return 0
            if sum(1 for l in u[r + 2 * s:] if l) != layer:
                return 0
            return val
        for i in range(r + s, n - s + 1):
            for j in range(r + s, n - s + 1):
                acc = defaultdict(int)
                for u in words:
                    fu = vec_val(u, i - r - s)
                    if not fu:
                        continue
                    for v in words:
                        fv = vec_val(v, j - r - s)
                        if fv:
                            acc[pairs_type[(u, v)]] += fu * fv
                want = {t: cf * scale for t, cf in P.items() if t[0] + t[2] + t[3] == i and t[1] + t[2] + t[3] == j}
                got = {t: v for t, v in acc.items() if v}
                ensure(got == want, f"block identity fails n={n} r={r} s={s} ({i},{j})")
                checked += 1
    print(f"  explicit block identity n={n}: {checked} block entries match polynomial coefficients")


def main():
    for n in (2, 3, 4):
        explicit_block_identity(n)
    allwords = lambda n: list(product(range(4), repeat=n))

    # [[5,1,3]] perfect code (cyclic XZZXI)
    g513 = [parse_word(w) for w in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ")]
    V = code_projector_vectors(5, g513, range(32))
    # pick two nonzero orthogonal logical vectors
    nz = [v for v in V if any(a != (0, 0) for a in v)]
    basis = []
    for v in nz:
        if all(inner(b, v) == (0, 0) for b in basis) and len(basis) < 2:
            basis.append(v)
    g, K = expectations(5, basis, allwords(5))
    validate("[[5,1,3]] full code (K=2)", 5, K, 3, g, True, False)
    psi = combos(basis, [[3, 4]])
    g, K = expectations(5, psi, allwords(5))
    validate("non-stabilizer state 3|a>+4|b> in [[5,1,3]]", 5, K, 3, g, False, True)

    # degenerate [[6,1,3]] from snapshot-independent construction: take witness rows
    # converted by the auditor (rows given in X|Z format) -> Pauli words
    import json
    from pathlib import Path
    snap = Path(sys.argv[1])
    def words_from_rows(n, rows):
        out = []
        for r in rows:
            xs, zs = r[:n], r[n + 1:]
            out.append(tuple({(0, 0): 0, (1, 0): 1, (1, 1): 2, (0, 1): 3}[(int(a), int(b))] for a, b in zip(xs, zs)))
        return out
    c = json.loads((snap / "certificates" / "s06_2_3_witness_all.json").read_bytes())
    g613 = words_from_rows(6, c["proof"]["rows"])
    V = code_projector_vectors(6, g613, range(64))
    nz = [v for v in V if any(a != (0, 0) for a in v)]
    basis = []
    for v in nz:
        if all(inner(b, v) == (0, 0) for b in basis) and len(basis) < 2:
            basis.append(v)
    g, K = expectations(6, basis, allwords(6))
    validate("degenerate [[6,1,3]] (impure, K=2) as general code", 6, K, 3, g, True, False)
    psi = combos(basis, [[1, 2]])
    g, K = expectations(6, psi, allwords(6))
    validate("non-stabilizer state in impure [[6,1,3]] (A1=1, so only d=1 rows)", 6, K, 1, g, False, False)

    # [[6,4,2]] : generic K=3 and K=5 rational subspaces (non-stabilizer codes)
    g642 = [parse_word("XXXXXX"), parse_word("ZZZZZZ")]
    V = code_projector_vectors(6, g642, range(64))
    nz = []
    for v in V:
        if any(a != (0, 0) for a in v) and all(inner(b, v) == (0, 0) for b in nz):
            nz.append(v)
    ensure(len(nz) == 16, "[[6,4,2]] dimension")
    W3 = combos(nz, [[1, 2, 0, 1, 3, 0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 1],
                     [0, 1, 1, 0, -1, 2, 0, 0, 1, 0, 0, 3, 0, 1, 0, 0],
                     [2, 0, 0, 1, 0, 0, 1, -2, 0, 1, 0, 0, 0, 0, 1, 1]])
    g, K = expectations(6, W3, allwords(6))
    validate("generic K=3 subspace of [[6,4,2]]", 6, K, 2, g, False, False)
    W5 = combos(nz, [[1 if (q * (p + 2)) % 7 == 1 else (q + p) % 3 - 1 for q in range(16)] for p in range(5)])
    g, K = expectations(6, W5, allwords(6))
    validate("generic K=5 subspace of [[6,4,2]]", 6, K, 2, g, False, False)

    # the report's signed control: 4 qubits, K=3
    g422 = [parse_word("XXXX"), parse_word("ZZZZ")]
    V = code_projector_vectors(4, g422, range(16))
    nz = []
    for v in V:
        if any(a != (0, 0) for a in v) and all(inner(b, v) == (0, 0) for b in nz):
            nz.append(v)
    W = combos(nz, [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    # remove line fixed by XXII and ZZII: project the 4-dim code onto complement
    line = code_projector_vectors(4, g422 + [parse_word("XXII"), parse_word("ZZII")], range(16))
    line = [v for v in line if any(a != (0, 0) for a in v)][0]
    # orthogonal complement inside code: Gram-Schmidt over Gaussian rationals via integer scaling
    comp = []
    for v in nz:
        a = inner(line, v)
        b = inner(line, line)
        # v' = b v - a line  (Gaussian integer)
        vp = [gadd(gmul(b, x), gmul((-a[0], -a[1]), y)) for x, y in zip(v, line)]
        if any(x != (0, 0) for x in vp):
            comp.append(vp)
    # take a spanning independent triple
    trip = []
    for v in comp:
        cand = trip + [v]
        Gm = [[inner(p, q) for q in cand] for p in cand]
        try:
            finv(Gm)
            trip = cand
        except StopIteration:
            pass
        if len(trip) == 3:
            break
    g, K = expectations(4, trip, allwords(4))
    vals = sorted(set(g.values()))
    validate(f"signed control K=3 (expectation values {[str(v) for v in vals]})", 4, K, 2, g, False, False)
    xs_check = None
    print("ALL REDUCTION CHECKS PASSED")


if __name__ == "__main__":
    main()
