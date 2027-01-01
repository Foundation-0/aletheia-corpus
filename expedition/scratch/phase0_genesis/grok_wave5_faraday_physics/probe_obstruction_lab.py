#!/usr/bin/env python3
"""Exact obstruction lab: dilation-shift determinants, SNF, F2 ranks,
piecewise orbits, and small-group scale-holonomy. Integers and Fraction only.
"""
from fractions import Fraction
import itertools
import sys

def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)

def det_int(A):
    """Exact determinant via Fraction elimination. Returns int."""
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] for i in range(n)]
    sign = 1
    for k in range(n):
        piv = None
        for i in range(k, n):
            if M[i][k] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        pk = M[k][k]
        for i in range(k + 1, n):
            f = M[i][k] / pk
            if f == 0:
                continue
            for j in range(k, n):
                M[i][j] -= f * M[k][j]
    d = Fraction(sign)
    for k in range(n):
        d *= M[k][k]
    check(d.denominator == 1, "det not integral")
    return int(d.numerator) * (1 if d >= 0 else -1) if False else int(d)


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    p = len(B)
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        for k in range(p):
            aik = A[i][k]
            if aik == 0:
                continue
            row = B[k]
            ci = C[i]
            for j in range(m):
                ci[j] += aik * row[j]
    return C


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def identity(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def perm_matrix(n, images):
    """Rows: (P u)_i = u_{images[i]}."""
    M = [[0] * n for _ in range(n)]
    for i, j in enumerate(images):
        M[i][j % n] += 1
    return M


def add_scaled(A, B, s):
    n = len(A)
    return [[A[i][j] + s * B[i][j] for j in range(n)] for i in range(n)]


def dilate_shift_matrix(n, a, b, c):
    """(Tu)_i = a*u_{i+1} + b*u_{i-1} + c*u_{2i}  over Z/nZ indices."""
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][(i + 1) % n] += a
        M[i][(i - 1) % n] += b
        M[i][(2 * i) % n] += c
    return M


def f2_rank(rows):
    """Rank over F2. rows are lists of 0/1."""
    A = [r[:] for r in rows]
    n = len(A)
    if n == 0:
        return 0
    m = len(A[0])
    rank = 0
    col = 0
    for r in range(n):
        while col < m:
            piv = None
            for i in range(r, n):
                if A[i][col] & 1:
                    piv = i
                    break
            if piv is None:
                col += 1
                continue
            A[r], A[piv] = A[piv], A[r]
            for i in range(n):
                if i != r and (A[i][col] & 1):
                    A[i] = [(A[i][j] ^ A[r][j]) for j in range(m)]
            rank += 1
            col += 1
            break
        else:
            break
    return rank


def snf_invariant_factors(A):
    """Smith normal form diagonal for a small integer matrix. Returns list."""
    M = [row[:] for row in A]
    n = len(M)
    m = len(M[0])
    r = 0
    while r < n and r < m:
        # find nonzero pivot
        piv = None
        best = None
        for i in range(r, n):
            for j in range(r, m):
                if M[i][j] != 0:
                    aval = abs(M[i][j])
                    if best is None or aval < best:
                        best = aval
                        piv = (i, j)
        if piv is None:
            break
        i0, j0 = piv
        if i0 != r:
            M[r], M[i0] = M[i0], M[r]
        if j0 != r:
            for i in range(n):
                M[i][r], M[i][j0] = M[i][j0], M[i][r]
        # eliminate
        changed = True
        guard = 0
        while changed and guard < 64:
            guard += 1
            changed = False
            pivv = M[r][r]
            if pivv < 0:
                for j in range(m):
                    M[r][j] = -M[r][j]
                pivv = -pivv
            for i in range(n):
                if i == r or M[i][r] == 0:
                    continue
                q = M[i][r] // pivv
                if q != 0:
                    for j in range(m):
                        M[i][j] -= q * M[r][j]
                    changed = True
                if M[i][r] != 0:
                    # remainder smaller: swap to reduce pivot
                    M[r], M[i] = M[i], M[r]
                    changed = True
                    pivv = abs(M[r][r])
            for j in range(m):
                if j == r or M[r][j] == 0:
                    continue
                q = M[r][j] // M[r][r]
                if q != 0:
                    for i in range(n):
                        M[i][j] -= q * M[i][r]
                    changed = True
                if M[r][j] != 0:
                    for i in range(n):
                        M[i][r], M[i][j] = M[i][j], M[i][r]
                    changed = True
        # ensure pivot divides all remaining entries; if not, repair
        pivv = abs(M[r][r])
        repaired = True
        guard2 = 0
        while repaired and guard2 < 32:
            guard2 += 1
            repaired = False
            for i in range(r + 1, n):
                for j in range(r + 1, m):
                    if M[i][j] % pivv != 0:
                        # add row i into row r then continue elimination style
                        for jj in range(m):
                            M[r][jj] += M[i][jj]
                        repaired = True
                        break
                if repaired:
                    break
            if repaired:
                # rerun column/row reduction for this r once
                changed = True
                guard = 0
                while changed and guard < 64:
                    guard += 1
                    changed = False
                    if M[r][r] < 0:
                        for j in range(m):
                            M[r][j] = -M[r][j]
                    pivv = M[r][r]
                    for i in range(n):
                        if i == r or M[i][r] == 0:
                            continue
                        q = M[i][r] // pivv
                        if q:
                            for j in range(m):
                                M[i][j] -= q * M[r][j]
                            changed = True
                        if M[i][r] != 0:
                            M[r], M[i] = M[i], M[r]
                            changed = True
                    for j in range(m):
                        if j == r or M[r][j] == 0:
                            continue
                        q = M[r][j] // M[r][r]
                        if q:
                            for i in range(n):
                                M[i][j] -= q * M[i][r]
                            changed = True
                        if M[r][j] != 0:
                            for i in range(n):
                                M[i][r], M[i][j] = M[i][j], M[i][r]
                            changed = True
                pivv = abs(M[r][r])
        r += 1
    diag = []
    k = 0
    while k < n and k < m and M[k][k] != 0:
        diag.append(abs(M[k][k]))
        k += 1
    # enforce divisibility chain by adjacent repairs if needed
    for i in range(len(diag) - 1):
        if diag[i + 1] % diag[i] != 0:
            g = gcd(diag[i], diag[i + 1])
            # not a full repair of off-diagonal; report raw and mark
            diag.append(-1)  # sentinel "chain broken"
            break
    return diag


def gcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def egcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


# ---------- group tables ----------

def mul_table_from_mul(elements, mul):
    idx = {g: i for i, g in enumerate(elements)}
    table = [[idx[mul(a, b)] for b in elements] for a in elements]
    inv = []
    e = idx[elements[0]] if False else None
    # identity is the unique g with g*g=g? better: find e such that e*g=g for all
    n = len(elements)
    for i in range(n):
        if all(table[i][j] == j for j in range(n)):
            e = i
            break
    for i in range(n):
        for j in range(n):
            if table[i][j] == e:
                inv.append(j)
                break
    return table, inv, e


def s3_elements():
    # permutations of 0,1,2 as tuples
    els = list(itertools.permutations(range(3)))
    def mul(a, b):
        # apply b first then a? composition a∘b means a(b(x)). Use right action: (ab)(x)=a(b(x))
        return tuple(a[b[x]] for x in range(3))
    return els, mul


def q8_elements():
    # (s, a) s in {1,-1}, a in {1,i,j,k} encoded 0,1,2,3
    names = []
    for s in (1, -1):
        for a in range(4):
            names.append((s, a))
    # mul: 1,i,j,k with i^2=j^2=k^2=-1, ij=k, ji=-k, jk=i, kj=-i, ki=j, ik=-j
    # indices 0:1, 1:i, 2:j, 3:k
    sign = [[0]*4 for _ in range(4)]
    val = [[0]*4 for _ in range(4)]
    # base
    base_sign = [
        [1, 1, 1, 1],
        [1, -1, 1, -1],
        [1, -1, -1, 1],
        [1, 1, -1, -1],
    ]
    base_val = [
        [0, 1, 2, 3],
        [1, 0, 3, 2],
        [2, 3, 0, 1],
        [3, 2, 1, 0],
    ]
    # Wait I should hand-check quaternion multiplication properly.
    # i*j = k, j*i = -k
    # j*k = i, k*j = -i
    # k*i = j, i*k = -j
    # i*i = -1, j*j = -1, k*k = -1
    # Let me rebuild base tables carefully.
    # val: 0=1,1=i,2=j,3=k
    prod = {
        (0, 0): (1, 0),
        (0, 1): (1, 1),
        (0, 2): (1, 2),
        (0, 3): (1, 3),
        (1, 0): (1, 1),
        (1, 1): (-1, 0),
        (1, 2): (1, 3),   # i j = k
        (1, 3): (-1, 2),  # i k = -j
        (2, 0): (1, 2),
        (2, 1): (-1, 3),  # j i = -k
        (2, 2): (-1, 0),
        (2, 3): (1, 1),   # j k = i
        (3, 0): (1, 3),
        (3, 1): (1, 2),   # k i = j
        (3, 2): (-1, 1),  # k j = -i
        (3, 3): (-1, 0),
    }
    def mul(a, b):
        sa, aa = a
        sb, bb = b
        ps, pv = prod[(aa, bb)]
        return (sa * sb * ps, pv)
    return names, mul


def a4_elements():
    els = [p for p in itertools.permutations(range(4)) if perm_sign(p) == 1]
    def mul(a, b):
        return tuple(a[b[x]] for x in range(4))
    return els, mul


def perm_sign(p):
    # sign of permutation tuple: +1 even, -1 odd. Count inversions mod 2, return 1 or -1.
    inv = 0
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                inv ^= 1
    return -1 if inv else 1


def heisenberg_mul(p):
    def mul(a, b):
        ax, ay, az = a
        bx, by, bz = b
        return ((ax + bx) % p, (ay + by) % p, (az + bz + ax * by) % p)
    els = list(itertools.product(range(p), repeat=3))
    return els, mul


def sl2_elements(p):
    els = []
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    if (a * d - b * c) % p == 1:
                        els.append((a, b, c, d))
    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a * e + b * g) % p, (a * f + b * h) % p,
                (c * e + d * g) % p, (c * f + d * h) % p)
    return els, mul


def run_det_sweep():
    print("=== DET dilation-shift (Tu)_i = a u_{i+1} + b u_{i-1} + c u_{2i} ===")
    for n in range(1, 25):
        rows = []
        for (a, b, c) in [(1, 0, 1), (1, 0, 0), (0, 0, 1), (1, -1, 1), (1, 1, 1), (1, 0, -1), (2, 0, 1), (1, -1, 0)]:
            M = dilate_shift_matrix(n, a, b, c)
            d = det_int(M)
            rows.append(str(d))
        odd = "ODD" if n % 2 else "EVEN"
        print(f"n={n:2d} {odd} " + " ".join(rows))


def run_char_sample():
    print("=== char poly coeffs of R+S (dilation + shift), low to high, for odd n ===")
    # det(xI - (R+S)) via interpolation: evaluate det(t I - M) at t=0..n
    for n in list(range(1, 17)):
        M = dilate_shift_matrix(n, 1, 0, 1)  # shift + dilate
        vals = []
        for t in range(0, n + 1):
            A = [[(t if i == j else 0) - M[i][j] for j in range(n)] for i in range(n)]
            vals.append(det_int(A))
        print(f"n={n:2d} vals {vals}")


def run_f2_rank():
    print("=== F2 rank of (As)_i = s_{2i} + s_{i+1} and kernel dim ===")
    for n in range(1, 33):
        rows = []
        for i in range(n):
            row = [0] * n
            row[(2 * i) % n] ^= 1
            row[(i + 1) % n] ^= 1
            rows.append(row)
        rk = f2_rank(rows)
        print(f"n={n:2d} rank={rk:2d} nullity={n-rk:2d} odd={n%2}")


def orbit_stats_piecewise(n, steps, seeds):
    """Φ(u)_i = u_{2i} + |u_{i+1}| - |u_{i-1}|. Track period / death / energy."""
    def step(u):
        v = [0] * n
        for i in range(n):
            v[i] = u[(2 * i) % n] + abs(u[(i + 1) % n]) - abs(u[(i - 1) % n])
        return v
    deaths = 0
    periods = {}
    max_energy = 0
    for seed in seeds:
        u = seed
        seen = {}
        died = False
        period = None
        for t in range(steps):
            key = tuple(u)
            if key in seen:
                period = t - seen[key]
                break
            seen[key] = t
            if all(x == 0 for x in u):
                died = True
                period = 1
                break
            energy = sum(abs(x) for x in u)
            if energy > max_energy:
                max_energy = energy
            u = step(u)
            if sum(abs(x) for x in u) > 10**6:
                period = -1  # blow
                break
        if died:
            deaths += 1
        periods[period] = periods.get(period, 0) + 1
    return deaths, periods, max_energy


def run_piecewise():
    print("=== piecewise scale-shear orbit census ===")
    for n in [3, 4, 5, 6, 7, 8, 9, 15]:
        seeds = []
        # all vectors in {-1,0,1}^n with not-too-many, cap
        count = 0
        for bits in itertools.product((-1, 0, 1), repeat=n):
            seeds.append(bits)
            count += 1
            if count >= 256:
                break
        deaths, periods, mx = orbit_stats_piecewise(n, 40, seeds)
        # compact period histogram
        items = sorted((k if k is not None else -9, v) for k, v in periods.items())
        print(f"n={n} seeds={len(seeds)} deaths={deaths} maxL1={mx} periods={items[:12]}")


def scale_holonomy_census(name, elements, mul, ns, steps):
    table, inv, e = mul_table_from_mul(elements, mul)
    nG = len(elements)
    print(f"=== scale holonomy {name} |G|={nG} id={e} ===")
    # verify identity and inverses
    for i in range(nG):
        check(table[e][i] == i and table[i][e] == i, "bad id")
        check(table[i][inv[i]] == e and table[inv[i]][i] == e, "bad inv")
    def apply(state):
        n = len(state)
        out = [0] * n
        for i in range(n):
            # g_i' = g_{2i} * g_{i+1} * inv(g_{2i})   pure conjugate: class rotation, skip
            # MIX: g_i' = g_{2i} * g_{i+1}
            out[i] = table[state[(2 * i) % n]][state[(i + 1) % n]]
        return out
    for n in ns:
        # generators: all tuples with entries in a small set of samples
        # Use single-support states and all states if nG^n small
        total = nG ** n
        if total <= 20000:
            # full enumeration of collapse time to constant? track image size of abelianization
            # abelianization proxy: order of each element
            orders = element_orders(table, e)
            # count states whose orbit hits the identity tuple within `steps`
            hit = 0
            period_hist = {}
            # too many to store orbits fully if 20000*steps. OK.
            for tup in itertools.product(range(nG), repeat=n):
                state = list(tup)
                seen = {}
                outcome = None
                for t in range(steps):
                    key = tuple(state)
                    if key in seen:
                        outcome = ("per", t - seen[key])
                        break
                    seen[key] = t
                    if all(x == e for x in state):
                        outcome = ("id", t)
                        hit += 1
                        break
                    state = apply(state)
                if outcome is None:
                    outcome = ("open", steps)
                period_hist[outcome] = period_hist.get(outcome, 0) + 1
            # compact
            id_hits = sum(v for k, v in period_hist.items() if k[0] == "id")
            pers = {}
            for (kind, val), c in period_hist.items():
                pers.setdefault(kind, {})
                pers[kind][val] = pers[kind].get(val, 0) + c
            print(f"  n={n} total={total} id_hits={id_hits} summary={ {k: dict(sorted(v.items())[:8]) for k,v in pers.items()} }")
        else:
            # sample structured seeds: constants, two-value, standard generators
            gens = [i for i in range(nG) if i != e][:6]
            seeds = []
            for g in gens:
                seeds.append(tuple(g for _ in range(n)))
                s = [e] * n
                s[0] = g
                seeds.append(tuple(s))
                s = [e] * n
                s[0] = g
                s[1] = g
                seeds.append(tuple(s))
            id_hits = 0
            for tup in seeds:
                state = list(tup)
                hit_id = False
                for t in range(steps):
                    if all(x == e for x in state):
                        hit_id = True
                        break
                    state = apply(state)
                if hit_id:
                    id_hits += 1
            print(f"  n={n} sampled={len(seeds)} id_hits={id_hits}")


def element_orders(table, e):
    nG = len(table)
    ords = []
    for i in range(nG):
        x = i
        o = 1
        while x != e:
            x = table[x][i] if False else table[x][i]
            # careful: table[x][i] is x * g_i if i is fixed generator? We want order of element i: i^k
            o += 1
            if o > nG + 2:
                break
        ords.append(o)
    # The loop above is wrong. Recompute properly.
    ords = []
    for i in range(nG):
        x = e
        o = 0
        while True:
            x = table[x][i]
            o += 1
            if x == e or o > nG + 2:
                break
        ords.append(o)
    return ords


def conserved_linear_search():
    """For linear map Φ = dilate + shift, find left-invariant vectors over Z: w^T Φ = w^T, i.e. kernel of Φ^T - I."""
    print("=== integer conserved linear forms for (Tu)_i = u_{i+1} + u_{2i} ===")
    for n in range(1, 22):
        M = dilate_shift_matrix(n, 1, 0, 1)
        # (Φ^T - I)^T w = 0 => (Φ - I)^T w = 0
        A = [[M[j][i] - (1 if i == j else 0) for j in range(n)] for i in range(n)]
        # kernel over Q via Fraction RREF, record dimension and a Z-basis content
        kdim, basis = kernel_basis(A)
        # also det
        d = det_int(M)
        print(f"n={n:2d} det={d} fixdim={kdim} basis={basis}")


def kernel_basis(A):
    """Kernel of integer matrix over Q. Returns (dim, list of int vectors)."""
    n = len(A)
    m = len(A[0])
    M = [[Fraction(A[i][j]) for j in range(m)] for i in range(n)]
    where = [-1] * m
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(n):
            if i == r or M[i][c] == 0:
                continue
            f = M[i][c]
            M[i] = [M[i][j] - f * M[r][j] for j in range(m)]
        where[c] = r
        r += 1
    free = [c for c in range(m) if where[c] < 0]
    basis = []
    for fcol in free:
        v = [Fraction(0) for _ in range(m)]
        v[fcol] = Fraction(1)
        for c in range(m):
            if where[c] >= 0:
                v[c] = -M[where[c]][fcol]
        # clear denominators
        dens = [x.denominator for x in v]
        gden = 1
        for d in dens:
            gden = gden * d // gcd(gden, d)  # lcm
        iv = [int(x * gden) for x in v]
        g = 0
        for x in iv:
            g = gcd(g, x)
        if g == 0:
            g = 1
        iv = [x // g for x in iv]
        basis.append(iv)
    return len(free), basis


def run_quadratic_invariants():
    """Search circulant quadratic invariants of Φ(u)_i = u_{2i}+u_{i+1}.
    Q(u) = sum_{k=0}^{n-1} c_k sum_i u_i u_{i+k}, c_k = c_{n-k}, unknown c.
    Impose Q(Φu)=Q(u) on enough test vectors, solve c.
    """
    print("=== circulant quadratic invariants of shift+dilate ===")
    for n in range(3, 16):
        M = dilate_shift_matrix(n, 1, 0, 1)
        # unknowns c_0..c_{floor n/2}
        m = n // 2 + 1
        # build linear conditions
        cols = []
        # use basis vectors and pairs
        tests = []
        for i in range(n):
            v = [0] * n
            v[i] = 1
            tests.append(v)
        for i in range(n):
            v = [0] * n
            v[i] = 1
            v[(i + 1) % n] = 1
            tests.append(v)
        for i in range(n):
            v = [0] * n
            v[i] = 2
            v[(i + 3) % n] = -1
            tests.append(v)
        A = []
        for u in tests:
            Tu = mat_vec(M, u)
            row = []
            for k in range(m):
                # coefficient of c_k in Q(Tu)-Q(u)
                def qk(vec, k):
                    s = 0
                    for i in range(n):
                        s += vec[i] * vec[(i + k) % n]
                    if k != 0 and (n - k) != k:
                        # c_k is shared with c_{n-k}; we store only k<=n/2 and the form uses both
                        pass
                    return s
                # Form: c_0 * sum u_i^2 + sum_{k=1}^{m-2} c_k * sum_i u_i (u_{i+k}+u_{i-k}) + maybe middle
                if k == 0:
                    diff = qk(Tu, 0) - qk(u, 0)
                elif 2 * k == n:
                    diff = qk(Tu, k) - qk(u, k)
                else:
                    diff = (qk(Tu, k) + qk(Tu, n - k)) - (qk(u, k) + qk(u, n - k))
                row.append(diff)
            A.append(row)
        dim, basis = kernel_basis(A)
        print(f"n={n:2d} quad_dim={dim} basis={basis}")


def cube_bianchi_ut4():
    """Symbolic-free: UT(4) entries as 6-tuples (a,d,f,b,e,c) over Z.
    Matrix:
      1 a b c
      0 1 d e
      0 0 1 f
      0 0 0 1
    Multiply and compute cube Bianchi defect for generic and random edges.
    """
    print("=== UT(4) cube Bianchi ===")

    def mul(x, y):
        a, d, f, b, e, c = x
        ap, dp, fp, bp, ep, cp = y
        # product matrix entries
        # a' = a+ap
        # d' = d+dp
        # f' = f+fp
        # b' = b + bp + a*dp
        # e' = e + ep + d*fp
        # c' = c + cp + a*ep + b*fp
        return (a + ap, d + dp, f + fp,
                b + bp + a * dp,
                e + ep + d * fp,
                c + cp + a * ep + b * fp)

    def inv(x):
        a, d, f, b, e, c = x
        # inverse: a'=-a, d'=-d, f'=-f
        # b' = -b + a*d
        # e' = -e + d*f
        # c' = -c + a*e + b*f - a*d*f
        return (-a, -d, -f,
                -b + a * d,
                -e + d * f,
                -c + a * e + b * f - a * d * f)

    E = (0, 0, 0, 0, 0, 0)
    # verify inv
    samples = [
        (1, 2, 3, 4, 5, 6),
        (0, -1, 2, 3, -4, 5),
        (2, 0, 1, 1, 1, 1),
    ]
    for s in samples:
        check(mul(s, inv(s)) == E and mul(inv(s), s) == E, "ut4 inv")

    # Cube edges: orient from 000 to +x,+y,+z.
    # Vertices bits xyz in 0..7.
    # For a random integer assignment of 12 edges, compute face holonomies
    # conjugated to vertex 0, product around the 3-boundary.
    # Standard identity: product should be E.
    def edge_key(v, direction):
        return (v, direction)

    import random
    rng = random.Random(0)
    failures = 0
    defects = []
    for trial in range(30):
        edges = {}
        for v in range(8):
            for direction in range(3):
                nv = v | (1 << direction)
                if nv == v:
                    continue  # already has that bit
                edges[(v, direction)] = tuple(rng.randint(-2, 3) for _ in range(6))
        # face holonomy for face perpendicular to axis `missing`, at base vertex with that bit 0
        # We compute the boundary of the cube as conjugated loop product.
        # Use a spanning tree gauge? Direct: the total holonomy of ∂ of the 3-cell
        # equals product of face loops each conjugated along a path from base.
        # Implement the 6 faces.
        def transport_path(path_edges):
            # path_edges list of (sign, edge_tuple_or_inv already applied)
            g = E
            for el in path_edges:
                g = mul(g, el)
            return g

        def face_loop(base, axis_a, axis_b):
            """Loop base -> +a -> +a+b -> +b -> base, group element at the start of the loop
            (not yet conjugated to 0). Returns holonomy sitting at `base`.
            """
            va = base
            ea = edges[(base, axis_a)]
            vb = base | (1 << axis_a)
            eb = edges[(vb, axis_b)]
            # return along -a from base+a+b, and -b from base+b
            vc = base | (1 << axis_b)
            # edge from vc along axis_a ends at base+a+b
            e_ret_a = edges[(vc, axis_a)]
            e_ret_b = edges[(base, axis_b)]
            # loop: +a, +b, -a, -b
            g = E
            g = mul(g, ea)
            g = mul(g, eb)
            g = mul(g, inv(e_ret_a))
            g = mul(g, inv(e_ret_b))
            return g

        # Conjugate face holonomy at `base` back to 0 along a fixed path (a bit-path).
        def path_to(base):
            g = E
            v = 0
            for bit in range(3):
                if (base >> bit) & 1:
                    g = mul(g, edges[(v, bit)])
                    v = v | (1 << bit)
            check(v == base, "path")
            return g

        def conj(p, h):
            return mul(mul(p, h), inv(p))

        # Order of faces in a Bianchi product. A known good order for the cube
        # (all faces oriented outward or consistently as boundary):
        # We test several products and record which identity holds.
        faces = []
        for a, b in ((0, 1), (1, 2), (2, 0)):
            for bitval, missing in ((0, ({0, 1, 2} - {a, b}).pop()),):
                pass
        # explicit 6 faces: fixed coordinate = 0 or 1
        face_specs = []
        for fixed in range(3):
            axes = [i for i in range(3) if i != fixed]
            for val in (0, 1):
                base = 0 if val == 0 else (1 << fixed)
                # orientation: flip if val==1 so boundary orientation matches
                face_specs.append((base, axes[0], axes[1], val))
        hol = []
        for base, a, b, val in face_specs:
            h = face_loop(base, a, b)
            if val == 1:
                h = inv(h)  # outward/inward flip attempt
            p = path_to(base)
            hol.append(conj(p, h))
        # product of all 6
        g = E
        for h in hol:
            g = mul(g, h)
        defects.append(g)
        if g != E:
            failures += 1
    print(f"failures_with_this_orientation={failures}/30")
    # show a few defects
    print("sample defects", defects[:5])


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "det"):
        run_det_sweep()
    if which in ("all", "f2"):
        run_f2_rank()
    if which in ("all", "ker"):
        conserved_linear_search()
    if which in ("all", "quad"):
        run_quadratic_invariants()
    if which in ("all", "piece"):
        run_piecewise()
    if which in ("all", "group"):
        els, mul = s3_elements()
        scale_holonomy_census("S3", els, mul, [1, 2, 3], 12)
        els, mul = q8_elements()
        scale_holonomy_census("Q8", els, mul, [1, 2, 3], 16)
        els, mul = a4_elements()
        scale_holonomy_census("A4", els, mul, [1, 2], 12)
    if which in ("all", "ut4"):
        cube_bianchi_ut4()
    if which in ("all", "char"):
        run_char_sample()


if __name__ == "__main__":
    main()
