#!/usr/bin/env python3
"""
witt1_oracle.py -- mistral-oracle CLEAN-ROOM exact Witt-1 F2 lifting oracle.
Zero shared code with skeptic_counter_round3.py / astra_walsh.py: own npz parser,
own convention discovery (validated by mod-2 contraction against the matmul tensor),
own Gaussian elimination over F2, own ghost classification, own Walsh frequency test.

Method (re-derived from scratch):
  A mod-2 bilinear scheme {u_h (x) v_h (x) w_h} for target T (mod 2) is lifted by
  choosing signs on support entries. Mod 4, with sign bits x (entry = (-1)^x):
    term product at cell = (-1)^{x_u+x_v+x_w} = 1 - 2*(x_u (+) x_v (+) x_w)  (mod 4)
  so sum over covering terms S_cell:  |S_cell| - 2*Σ_{h in S} (x_u (+) x_v (+) x_w)
  ≡ T[cell] (mod 4)  <=>  Σ_{h in S} (x_{h0a} + x_{h1b} + x_{h2c}) ≡ (|S|-T)/2  (mod 2)
  -- an exact F2 LINEAR system (Witt-1). Gauge: min support index of modes 0,1 of
  each term fixed to +1 (pair-flip gauge freedom), all mode-2 entries free.
  Augmented/full mode (seq-7 carry synthesis): allow ANY even coefficient change
  F' = F + 2Δ on every position (support +1 -> +3 or -1, zero -> ±2); mod 4 the
  cross terms vanish so it is again F2-linear in Δ mod 2, with derivative rows
  (change of u_h[i] by 2 moves cell (i,b,c) by 2*v_h[b]*w_h[c]).
  Ghosts: |S_cell| <= 2 forces the mod-4 sum to be exact over Z; |S| >= 3 can give
  mod-4 ghosts (e.g. |S|=3, all signs -1: sum -3 ≡ 1 mod 4). Witt-2 (mod 8) is
  again linear once the mod-4 solution is fixed.
  Walsh criterion (Astra seq-5B, tested here): on the solution coset x0 + N*y the
  cell sum is Σ_h (-1)^{c_h + φ_h·y}; ghost-free at cell iff the signed frequency
  counts cancel at every nonzero frequency φ and equal T at φ=0.
"""
import ast
import json
import struct
import sys
import zipfile
from collections import Counter
from itertools import product

WS = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_grok47_pisot_witt_fmm/'
SRC = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/'

# ---------------------------------------------------------------- targets
def matmul_tensor(dims):
    """dims = (n, m, p): A n x m row-major, B m x p row-major, C n x p row-major.
    Returns dict cell (a,b,c) -> 0/1 and the cell list."""
    n, m, p = dims
    da, db, dc = n * m, m * p, n * p
    T = {}
    cells = list(product(range(da), range(db), range(dc)))
    for a, b, c in cells:
        i, j = a // m, a % m
        j2, k = b // p, b % p
        i2, k2 = c // p, c % p
        T[(a, b, c)] = int(j == j2 and i == i2 and k == k2)
    return T, cells, (da, db, dc)

# ---------------------------------------------------------------- npz parser (stdlib only)
def read_npy(b):
    assert b[:6] == b'\x93NUMPY', 'bad magic'
    major = b[6]
    if major == 1:
        hlen = struct.unpack('<H', b[8:10])[0]
        off = 10
    else:
        hlen = struct.unpack('<I', b[8:12])[0]
        off = 12
    header = ast.literal_eval(b[off:off + hlen].decode('latin1'))
    return header, b[off + hlen:]

def load_npz_square(path, key):
    """Returns raw int arrays X[t][i][h] for t in 0..2 (square schemes only)."""
    with zipfile.ZipFile(path) as z:
        b = z.read(key + '.npy')
    header, data = read_npy(b)
    assert header['descr'] == '<i8' and not header['fortran_order']
    shape = header['shape']
    assert len(shape) == 3 and shape[0] == 3, f'non-square or bad shape {shape}'
    _, m, r = shape
    vals = struct.unpack('<' + 'q' * (3 * m * r), data)
    assert set(vals) <= {0, 1}, 'non-binary entry'
    X = [[[vals[(t * m + i) * r + h] for h in range(r)] for i in range(m)] for t in range(3)]
    return X, m, r

# ---------------------------------------------------------------- convention discovery
def transpose_index(i, n):
    return (i % n) * n + i // n

def terms_from_raw(X, m, r, tmask, n):
    """tmask: 3-bit mask; bit t set => mode t stored transposed.
    Returns terms as list of 3-tuples of frozensets of ACTUAL flat indices."""
    terms = []
    for h in range(r):
            term = []
            for t in range(3):
                s = set()
                for i in range(m):
                    if X[t][i][h]:
                        s.add(transpose_index(i, n) if (tmask >> t) & 1 else i)
                term.append(frozenset(s))
            terms.append(tuple(term))
    return terms

def contract_mod2(terms, cells, dims3):
    da, db, dc = dims3
    acc = Counter()
    for u, v, w in terms:
        for a in u:
            for b in v:
                for c in w:
                    acc[(a, b, c)] ^= 1
    return acc

def discover_convention(X, m, r, T, cells, dims3, n):
    """Try all 8 transpose masks; return those where mod-2 contraction == T."""
    good = []
    for tmask in range(8):
        terms = terms_from_raw(X, m, r, tmask, n)
        acc = contract_mod2(terms, cells, dims3)
        ok = all(acc.get(cell, 0) == T[cell] for cell in cells)
        if ok:
            good.append((tmask, terms))
    return good

# ---------------------------------------------------------------- scheme loaders
def load_npz_scheme(path, key, dims):
    X, m, r = load_npz_square(path, key)
    n = dims[0]
    assert dims == (n, n, n) and m == n * n
    T, cells, dims3 = matmul_tensor(dims)
    good = discover_convention(X, m, r, T, cells, dims3, n)
    assert good, f'no valid convention for {key}'
    tmask, terms = good[0]
    return terms, T, cells, dims3, tmask, len(good)

def load_alphatensor_json(path, dims):
    """known/alpha_tensor/*.json: u,v row-major; w stored transposed (discovered)."""
    d = json.load(open(path))
    n = dims[0]
    m = n * n
    r = d['m']
    assert d['n'] == list(dims)
    raw = []
    for t, key in enumerate(('u', 'v', 'w')):
        raw.append([[d[key][h][i] for h in range(r)] for i in range(m)])
    # discover transpose mask by exact integer contraction
    T, cells, dims3 = matmul_tensor(dims)
    best = None
    for tmask in range(8):
        terms = []
        for h in range(r):
            term = []
            for t in range(3):
                s = {}
                for i in range(m):
                    c = raw[t][i][h]
                    if c:
                        j = transpose_index(i, n) if (tmask >> t) & 1 else i
                        s[j] = s.get(j, 0) + c
                term.append(s)
            terms.append(tuple(term))
        acc = Counter()
        for u, v, w in terms:
            for a, ca in u.items():
                for b, cb in v.items():
                    for c, cc in w.items():
                        acc[(a, b, c)] += ca * cb * cc
        if all(acc.get(cell, 0) == T[cell] for cell in cells):
            best = (tmask, terms)
            break
    assert best, f'no valid convention for {path}'
    tmask, zterms = best
    # mod-2 support = entries with ODD coefficient (even entries vanish mod 2)
    terms = [tuple(frozenset(i for i, c in vec.items() if c % 2 != 0) for vec in term)
             for term in zterms]
    return terms, zterms, T, cells, dims3, tmask

def load_laderman(path, dims=(3, 3, 3)):
    src = open(path).read()
    # Mathematica list syntax -> python literal
    py = src.replace('{', '[').replace('}', ']')
    data = ast.literal_eval(py)
    assert len(data) == 23
    n = 3
    raw = []
    for term in data:
        mats = []
        for t in range(3):
            mat = term[t]
            mats.append([[mat[i][j] for j in range(n)] for i in range(n)])
        raw.append(mats)
    T, cells, dims3 = matmul_tensor(dims)
    best = None
    for tmask in range(8):
        zterms = []
        for mats in raw:
            vecs = []
            for t in range(3):
                vec = {}
                for i in range(n):
                    for j in range(n):
                        c = mats[t][i][j]
                        if c:
                            ii, jj = (j, i) if (tmask >> t) & 1 else (i, j)
                            vec[ii * n + jj] = vec.get(ii * n + jj, 0) + c
                vecs.append(vec)
            zterms.append(tuple(vecs))
        acc = Counter()
        for u, v, w in zterms:
            for a, ca in u.items():
                for b, cb in v.items():
                    for c, cc in w.items():
                        acc[(a, b, c)] += ca * cb * cc
        if all(acc.get(cell, 0) == T[cell] for cell in cells):
            best = (tmask, zterms)
            break
    assert best, 'Laderman Z contraction failed under all conventions'
    tmask, zterms = best
    print(f'   (laderman .m convention tmask={tmask})')
    terms = [tuple(frozenset(vec) for vec in term) for term in zterms]
    return terms, zterms, T, cells, dims3

def strassen_zterms():
    """Clean-room Strassen 2x2 (7 products), row-major flattening a=2i+j."""
    def vec(terms):
        v = [0] * 4
        for (i, j), c in terms.items():
            v[2 * i + j] += c
        return v
    A = [vec({(0, 0): 1, (1, 1): 1}), vec({(1, 0): 1, (1, 1): 1}), vec({(0, 0): 1}),
         vec({(1, 1): 1}), vec({(0, 0): 1, (0, 1): 1}), vec({(1, 0): 1, (0, 0): -1}),
         vec({(0, 1): 1, (1, 1): -1})]
    B = [vec({(0, 0): 1, (1, 1): 1}), vec({(0, 0): 1}), vec({(0, 1): 1, (1, 1): -1}),
         vec({(1, 0): 1, (0, 0): -1}), vec({(1, 1): 1}), vec({(0, 0): 1, (0, 1): 1}),
         vec({(1, 0): 1, (1, 1): 1})]
    # C11 = M1+M4-M5+M7 ; C12 = M3+M5 ; C21 = M2+M4 ; C22 = M1-M2+M3+M6
    W = [vec({(0, 0): 1, (1, 1): 1}), vec({(1, 0): 1, (1, 1): -1}), vec({(0, 1): 1, (1, 1): 1}),
         vec({(0, 0): 1, (1, 0): 1}), vec({(0, 0): -1, (0, 1): 1}), vec({(1, 1): 1}),
         vec({(0, 0): 1})]
    zterms = []
    for h in range(7):
        zterms.append(tuple({i: c for i, c in enumerate(v) if c} for v in (A[h], B[h], W[h])))
    T, cells, dims3 = matmul_tensor((2, 2, 2))
    acc = Counter()
    for u, v, w in zterms:
        for a, ca in u.items():
            for b, cb in v.items():
                for c, cc in w.items():
                    acc[(a, b, c)] += ca * cb * cc
    assert all(acc.get(cell, 0) == T[cell] for cell in cells), 'Strassen Z contraction failed'
    terms = [tuple(frozenset(vec) for vec in term) for term in zterms]
    return terms, zterms, T, cells, dims3

def strassen2_zterms():
    """Strassen (x) Strassen -> 4x4 rank 49, clean-room Kronecker construction."""
    _, s_terms, _, _, _ = strassen_zterms()  # zterms (dicts)
    def kron4(v1, v2):
        # 4x4 row-major index 4*(2*i1+i2)+(2*j1+j2); block (i1,j1) from v1, (i2,j2) from v2
        out = {}
        for i1 in range(2):
            for j1 in range(2):
                c1 = v1.get(2 * i1 + j1, 0)
                if not c1:
                    continue
                for i2 in range(2):
                    for j2 in range(2):
                        c2 = v2.get(2 * i2 + j2, 0)
                        if c2:
                            out[4 * (2 * i1 + i2) + (2 * j1 + j2)] = c1 * c2
        return out
    zterms = []
    for h1 in range(7):
        for h2 in range(7):
            t1, t2 = s_terms[h1], s_terms[h2]
            zterms.append(tuple(kron4(t1[t], t2[t]) for t in range(3)))
    T, cells, dims3 = matmul_tensor((4, 4, 4))
    acc = Counter()
    for u, v, w in zterms:
        for a, ca in u.items():
            for b, cb in v.items():
                for c, cc in w.items():
                    acc[(a, b, c)] += ca * cb * cc
    assert all(acc.get(cell, 0) == T[cell] for cell in cells), 'Strassen^2 Z contraction failed'
    terms = [tuple(frozenset(vec) for vec in term) for term in zterms]
    return terms, zterms, T, cells, dims3

def load_seed43(path):
    """43-term <3,3,3> mod-2 seed from fmm_family.py SEEDS[2] (data parsed via AST)."""
    tree = ast.parse(open(path).read())
    seeds = None
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id == 'SEEDS':
                    seeds = ast.literal_eval(node.value)
    assert seeds is not None
    dims, phi, code = seeds[2]
    assert tuple(dims) == (9, 9, 9) and len(code) == 43
    q = 2
    terms = []
    for t in code:
        vecs = []
        for x, dd in zip(t, dims):
            vecs.append(frozenset(k for k in range(dd) if (x // (q ** k)) % q))
        terms.append(tuple(vecs))
    # fixed target per FMM_PROOF spec: M_h, h=q+1=3: e_{3i+j} (x) e_{3j+k} (x) e_{3k+i}
    T = {}
    cells = list(product(range(9), repeat=3))
    for a, b, c in cells:
        T[(a, b, c)] = int(a % 3 == b // 3 and b % 3 == c // 3 and c % 3 == a // 3)
    acc = contract_mod2(terms, cells, (9, 9, 9))
    assert all(acc.get(cell, 0) == T[cell] for cell in cells), 'seed43 mod-2 contraction failed'
    return terms, T, cells, (9, 9, 9)

def load_astra121_445(path):
    """ASTRA121 integer 4x4x5 rank-63 scheme (coefficients in {0,±1,±2})."""
    d = json.load(open(path))
    assert d['shape'] == [4, 4, 5]
    da, db, dc = 16, 20, 20
    zterms = []
    for term in d['terms']:
        vecs = []
        for t in range(3):
            vec = {i: c for i, c in enumerate(term[t]) if c}
            vecs.append(vec)
        zterms.append(tuple(vecs))
    # order: A[i,j] i*4+j ; B[j,h] j*5+h ; C[i,h] h*4+i  (C column-major)
    T = {}
    cells = list(product(range(da), range(db), range(dc)))
    for a, b, c in cells:
        i, j = a // 4, a % 4
        j2, h = b // 5, b % 5
        h2, i2 = c // 4, c % 4
        T[(a, b, c)] = int(j == j2 and h == h2 and i == i2)
    acc = Counter()
    for u, v, w in zterms:
        for a, ca in u.items():
            for b, cb in v.items():
                for c, cc in w.items():
                    acc[(a, b, c)] += ca * cb * cc
    zok = all(acc.get(cell, 0) == T[cell] for cell in cells)
    terms = [tuple(frozenset(i for i, c in vec.items() if c % 2 != 0) for vec in term)
             for term in zterms]
    acc2 = contract_mod2(terms, cells, (da, db, dc))
    mod2ok = all(acc2.get(cell, 0) == T[cell] for cell in cells)
    return terms, zterms, T, cells, (da, db, dc), zok, mod2ok

# ---------------------------------------------------------------- F2 linear algebra
def gauss(rows):
    """rows: list of (mask, rhs, tag). mask bits = variables, rhs in bit -1 handled
    separately. Returns (pivots dict col->(mask,rhs,comb), inconsistent certificate
    as list of tags or None, rank). comb = bitmask over row indices."""
    pivots = {}
    cert = None
    for idx, (mask, rhs, tag) in enumerate(rows):
        m, r, comb = mask, rhs, 1 << idx
        while m:
            col = m.bit_length() - 1
            if col in pivots:
                pm, pr, pc = pivots[col]
                m ^= pm
                r ^= pr
                comb ^= pc
            else:
                pivots[col] = (m, r, comb)
                break
        if m == 0 and r == 1:
            if cert is None:
                cert = comb
    return pivots, cert, len(pivots)

def solve_all(pivots, nvars, rows=None):
    """Returns (particular solution bitmask, nullspace basis list of bitmasks)."""
    free = [c for c in range(nvars) if c not in pivots]
    # particular solution: set free vars = 0, back-substitute
    x0 = 0
    for col in sorted(pivots):
        m, r, _ = pivots[col]
        rest = m ^ (1 << col)
        val = r
        mm = rest
        while mm:
            b = mm & -mm
            i = b.bit_length() - 1
            if (x0 >> i) & 1:
                val ^= 1
            mm ^= b
        if val:
            x0 |= 1 << col
    basis = []
    for f in free:
        x = 1 << f
        for col in sorted(pivots):
            m, r, _ = pivots[col]
            # equation parity(m . x) = r determines x_col from lower cols (all final)
            rest = m ^ (1 << col)
            val = r
            mm = rest
            while mm:
                b = mm & -mm
                i = b.bit_length() - 1
                if (x >> i) & 1:
                    val ^= 1
                mm ^= b
            if val:
                x |= 1 << col
            else:
                x &= ~(1 << col)
        basis.append(x ^ x0)  # homogeneous nullspace vector = affine(f=1) (+) particular
    # sanity: every basis vector must lie in the nullspace
    if rows is not None:
        for nv in basis:
            for mask, rhs, cell in rows:
                assert (mask & nv).bit_count() % 2 == 0, f'nullspace vector violates row at {cell}'
    return x0, basis

# ---------------------------------------------------------------- Witt-1 engines
def build_sign_system(terms, T, cells):
    """Gauge-fixed sign-mode Witt-1 system. Returns (rows, varmap, nvars, Scells).
    rows: list of (mask, rhs, cell). varmap: (h,t,i) -> bit."""
    varmap = {}
    bits = []
    for h, term in enumerate(terms):
        for t in range(3):
            sup = sorted(term[t])
            for i in sup:
                if t < 2 and i == sup[0]:
                    continue  # gauge-fixed to +1
                varmap[(h, t, i)] = len(bits)
                bits.append((h, t, i))
    nvars = len(bits)
    Scells = {}
    for cell in cells:
        a, b, c = cell
        S = [h for h, (u, v, w) in enumerate(terms) if a in u and b in v and c in w]
        Scells[cell] = S
    rows = []
    for cell in cells:
        a, b, c = cell
        S = Scells[cell]
        k = len(S)
        t = T[cell]
        assert (k - t) % 2 == 0, f'mod-2 correctness violated at {cell}'
        rhs = ((k - t) // 2) & 1
        mask = 0
        for h in S:
            for tt, idx in ((0, a), (1, b), (2, c)):
                j = varmap.get((h, tt, idx))
                if j is not None:
                    mask |= 1 << j
        rows.append((mask, rhs, cell))
    return rows, varmap, nvars, Scells, bits

def build_full_system(terms, T, cells, dims3, cur=None):
    """Augmented (x,Delta) Witt-1 system: every coefficient position gets a variable.
    cur: optional current integer coefficient vectors (list of terms of dicts);
    default = 0/1 support. Returns (rows, nvars, positions)."""
    da, db, dc = dims3
    ms = (da, db, dc)
    positions = [(h, t, i) for h in range(len(terms)) for t in range(3) for i in range(ms[t])]
    nvars = len(positions)
    posbit = {p: k for k, p in enumerate(positions)}
    if cur is None:
        cur = [tuple({i: 1 for i in term[t]} for t in range(3)) for term in terms]
    # residual E[cell] = current contraction - T
    E = {}
    for cell in cells:
        a, b, c = cell
        s = -T[cell]
        for u, v, w in cur:
            ca = u.get(a, 0)
            if ca:
                cb = v.get(b, 0)
                if cb:
                    cc = w.get(c, 0)
                    if cc:
                        s += ca * cb * cc
        E[cell] = s
    rows = []
    for cell in cells:
        a, b, c = cell
        e = E[cell]
        assert e % 2 == 0, f'odd residual at {cell}'
        rhs = (e // 2) & 1
        mask = 0
        coord = (a, b, c)
        for h, (u, v, w) in enumerate(cur):
            vecs = (u, v, w)
            for t in range(3):
                others = [vecs[t2].get(coord[t2], 0) for t2 in range(3) if t2 != t]
                if all(others):
                    mask |= 1 << posbit[(h, t, coord[t])]
        rows.append((mask, rhs, cell))
    return rows, nvars, positions, E, cur

def witt1_run(name, terms, T, cells, dims3, mode='sign', max_enum=18, walsh=True,
              cert_cells=None):
    """Full Witt-1 analysis of one scheme. Returns result dict."""
    res = {'name': name, 'R': len(terms), 'mode': mode}
    if mode == 'sign':
        rows, varmap, nvars, Scells, bits = build_sign_system(terms, T, cells)
    else:
        rows, nvars, positions, E, cur = build_full_system(terms, T, cells, dims3)
        varmap = None
    # fold rhs into bit 0 for certificate comparisons? keep separate; cert check below
    pivots, cert, rank = gauss(rows)
    res['nvars'] = nvars
    res['rank'] = rank
    res['nullity'] = nvars - rank
    res['inconsistent'] = cert is not None
    if cert is not None:
        tags = [rows[i][2] for i in range(len(rows)) if (cert >> i) & 1]
        res['cert_size'] = len(tags)
        res['cert_cells'] = tags
        # verify certificate independently: XOR of masks == 0, XOR of rhs == 1
        xm, xr = 0, 0
        for i in range(len(rows)):
            if (cert >> i) & 1:
                xm ^= rows[i][0]
                xr ^= rows[i][1]
        assert xm == 0 and xr == 1, 'certificate self-check failed'
        res['cert_verified'] = True
        return res
    x0, basis = solve_all(pivots, nvars, rows)
    res['nullity'] = len(basis)
    # particular solution check
    for mask, rhs, cell in rows:
        assert ((mask & x0).bit_count() & 1) == rhs, f'particular solution wrong at {cell}'
    if mode == 'sign':
        # enumerate solutions, classify ghosts exactly over Z
        d = len(basis)
        res['enum'] = d <= max_enum
        if d <= max_enum:
            counts = Counter()
            ghost_example = None
            maxabs = 0
            for y in range(1 << d):
                x = x0
                yy = y
                j = 0
                while yy:
                    if yy & 1:
                        x ^= basis[j]
                    yy >>= 1
                    j += 1
                # build signed vectors
                residual_bad = None
                exact = True
                mod8 = True
                for cell in cells:
                    a, b, c = cell
                    s = -T[cell]
                    for h, (u, v, w) in enumerate(terms):
                        if a in u and b in v and c in w:
                            su = 1
                            for tt, idx in ((0, a), (1, b), (2, c)):
                                j2 = varmap.get((h, tt, idx))
                                if j2 is not None and (x >> j2) & 1:
                                    su = -su
                            s += su
                    if s != 0:
                        exact = False
                        if s % 8 != 0:
                            mod8 = False
                        if residual_bad is None:
                            residual_bad = (cell, s)
                        maxabs = max(maxabs, abs(s))
                    # note: mod-4 guaranteed by construction
                    assert s % 4 == 0, f'mod-4 violated at {cell}: {s}'
                if exact:
                    counts['exact_Z'] += 1
                elif mod8:
                    counts['mod8_ghost'] += 1
                    if ghost_example is None:
                        ghost_example = residual_bad
                else:
                    counts['mod4_only_ghost'] += 1
                    if ghost_example is None:
                        ghost_example = residual_bad
            res['counts'] = dict(counts)
            res['ghost_example'] = ghost_example
            res['max_abs_residual'] = maxabs
        # Walsh frequency criterion per cell (polynomial time, any nullity)
        if walsh:
            d = len(basis)
            ghost_capable = []
            for cell in cells:
                S = Scells[cell]
                if len(S) < 3:
                    continue
                a, b, c = cell
                freq = Counter()
                freq[0] -= T[cell]
                for h in S:
                    # parity functional L_h(x) = x_{h0a} (+) x_{h1b} (+) x_{h2c}
                    js = [varmap.get((h, tt, idx)) for tt, idx in ((0, a), (1, b), (2, c))]
                    js = [j for j in js if j is not None]
                    const = 0
                    for j in js:
                        if (x0 >> j) & 1:
                            const ^= 1
                    phi = 0
                    for k, nv in enumerate(basis):
                        p = 0
                        for j in js:
                            if (nv >> j) & 1:
                                p ^= 1
                        if p:
                            phi |= 1 << k
                    freq[phi] += 1 if const == 0 else -1
                if any(v != 0 for v in freq.values()):
                    ghost_capable.append(cell)
            res['walsh_ghost_capable_cells'] = len(ghost_capable)
            res['walsh_cells'] = ghost_capable[:5]
    else:
        # full mode: report consistency; if consistent, apply delta and check mod 4
        d = len(basis)
        res['nullity'] = d
        if d <= max_enum:
            # apply particular solution: F' = F + 2*delta
            delta = x0
            newcur = []
            for h, term in enumerate(terms):
                vecs = []
                for t in range(3):
                    vec = dict(cur[h][t])
                    for i in range(dims3[t]):
                        bit = (h, t, i)
                        # position index
                        pass
                    vecs.append(vec)
                newcur.append(tuple(vecs))
            # rebuild properly using positions list
            newcur = [tuple(dict(cur[h][t]) for t in range(3)) for h in range(len(terms))]
            for k, (h, t, i) in enumerate(positions):
                if (delta >> k) & 1:
                    newcur[h][t][i] = newcur[h][t].get(i, 0) + 2
            # check mod 4
            bad4 = 0
            badZ = 0
            maxabs = 0
            for cell in cells:
                a, b, c = cell
                s = -T[cell]
                for u, v, w in newcur:
                    ca = u.get(a, 0)
                    if ca:
                        cb = v.get(b, 0)
                        if cb:
                            cc = w.get(c, 0)
                            if cc:
                                s += ca * cb * cc
                if s % 4 != 0:
                    bad4 += 1
                if s != 0:
                    badZ += 1
                    maxabs = max(maxabs, abs(s))
            res['particular_mod4_errors'] = bad4
            res['particular_Z_errors'] = badZ
            res['particular_max_abs'] = maxabs
    return res

# ---------------------------------------------------------------- certificate cross-check
def verify_external_cert(name, cert_path, rows):
    """XOR the listed cells' rows (mask<<1 | rhs) and check == 1."""
    idxs = list(map(int, open(cert_path).read().split()))
    by_cell = {cell: (mask, rhs) for mask, rhs, cell in rows}
    x = 0
    for k in idxs:
        # cert indices are flat cell indices k = (a*db + b)*dc + c
        found = None
        for cell, (mask, rhs) in by_cell.items():
            pass
        # build flat index map once (done by caller via rows order = cells order)
        x ^= (by_cell_flat[k][0] << 1) | by_cell_flat[k][1]
    return x == 1, len(idxs)

# ---------------------------------------------------------------- main battery
def main():
    only = sys.argv[1] if len(sys.argv) > 1 else None
    results = []

    def run(name, terms, T, cells, dims3, modes=('sign', 'full'), **kw):
        if only and only not in name:
            return
        for mode in modes:
            r = witt1_run(f'{name}[{mode}]', terms, T, cells, dims3, mode=mode, **kw)
            results.append(r)
            print_result(r)

    def print_result(r):
        line = (f"{r['name']:28s} R={r['R']:3d} vars={r['nvars']:5d} rank={r['rank']:5d} "
                f"null={r['nullity']:4d}")
        if r['inconsistent']:
            line += f" INCONSISTENT (cert {r['cert_size']} cells, self-verified)"
        else:
            line += " consistent"
            if 'counts' in r:
                line += f" enum={r['counts']}"
                if r.get('ghost_example'):
                    line += f" ghost_ex={r['ghost_example']}"
            if 'walsh_ghost_capable_cells' in r:
                line += f" walsh_ghost_cells={r['walsh_ghost_capable_cells']}"
            if 'particular_mod4_errors' in r:
                line += (f" particular: mod4_err={r['particular_mod4_errors']}"
                         f" Z_err={r['particular_Z_errors']} max|res|={r['particular_max_abs']}")
        print(line, flush=True)

    npz = WS + 'astra_f2.npz'
    # --- AlphaTensor official F2 factorizations (square) ---
    for key, dims in (('2,2,2', (2, 2, 2)), ('3,3,3', (3, 3, 3)), ('4,4,4', (4, 4, 4)),
                      ('5,5,5', (5, 5, 5))):
        terms, T, cells, dims3, tmask, ngood = load_npz_scheme(npz, key, dims)
        print(f'--- npz {key}: R={len(terms)} convention tmask={tmask} ({ngood} valid) ---')
        run(f'alpha{key.replace(",", "")}', terms, T, cells, dims3)

    # --- clean-room Strassen & Strassen^2 ---
    terms, zt, T, cells, dims3 = strassen_zterms()
    print('--- clean-room Strassen 2x2 R=7 (Z-verified) ---')
    run('strassen_clean', terms, T, cells, dims3)
    terms, zt, T, cells, dims3 = strassen2_zterms()
    print('--- clean-room Strassen^2 4x4 R=49 (Z-verified) ---')
    run('strassen2_clean', terms, T, cells, dims3, max_enum=0)

    # --- Laderman classic ---
    terms, zt, T, cells, dims3 = load_laderman(
        SRC + 'portals_dec31_fmm_budnitz/t0_raw/fastmatrixmultiplication/schemes/known/classic/Laderman-333-23-98.m')
    print('--- Laderman 3x3 R=23 (Z-verified) ---')
    run('laderman23', terms, T, cells, dims3)

    # --- AlphaTensor JSON integer schemes (mod-2 support) ---
    at = SRC + 'portals_dec31_fmm_budnitz/t0_raw/fastmatrixmultiplication/schemes/known/alpha_tensor/'
    for fn, dims in (('2x2x2_m7_ZT.json', (2, 2, 2)), ('3x3x3_m23_Z.json', (3, 3, 3)),
                     ('4x4x4_m49_ZT.json', (4, 4, 4)), ('4x4x5_m63_Z.json', None)):
        if dims is None:
            continue  # rectangular handled via ASTRA121 json below
        terms, zt, T, cells, dims3, tmask = load_alphatensor_json(at + fn, dims)
        print(f'--- alpha_tensor {fn}: R={len(terms)} tmask={tmask} (Z-verified) ---')
        run(fn.split('_')[0] + '_json', terms, T, cells, dims3)

    # --- 43-term <3,3,3> mod-2 seed ---
    terms, T, cells, dims3 = load_seed43(SRC + 'vibe_swarm_ultra_witt_fmm_rank/fmm_family.py')
    print('--- seed43 <3,3,3> mod-2 (mod-2-verified vs fixed target) ---')
    run('seed43', terms, T, cells, dims3)

    # --- ASTRA121 integer 4x4x5 rank 63 ---
    terms, zt, T, cells, dims3, zok, mod2ok = load_astra121_445(
        SRC + 'portals_dec31_fmm_budnitz/astra121_flip_witt_cohomology_and_alphatensor_r47/integer_445_rank63.json')
    print(f'--- ASTRA121 4x4x5 R=63: exact-Z={zok} mod2={mod2ok} ---')
    run('astra121_445', terms, T, cells, dims3, max_enum=0)

    # --- cross-check Astra's external certificates on alpha4 ---
    if not only or 'cert' in only:
        terms, T, cells, dims3, tmask, _ = load_npz_scheme(npz, '4,4,4', (4, 4, 4))
        for mode, cert in (('sign', WS + 'astra_alpha4_sign_4.cert'),
                           ('full', WS + 'astra_alpha4_full_4.cert')):
            if mode == 'sign':
                rows, varmap, nvars, Scells, bits = build_sign_system(terms, T, cells)
            else:
                rows, nvars, positions, E, cur = build_full_system(terms, T, cells, dims3)
            # flat cell index k = (a*db + b)*dc + c ; rows are in cells order
            da, db, dc = dims3
            by_flat = {}
            for mask, rhs, cell in rows:
                a, b, c = cell
                by_flat[(a * db + b) * dc + c] = (mask, rhs)
            idxs = list(map(int, open(cert).read().split()))
            x = 0
            for k in idxs:
                mask, rhs = by_flat[k]
                x ^= (mask << 1) | rhs
            ok = (x == 1)
            print(f'CERT {cert.split("/")[-1]} ({mode} mode, {len(idxs)} cells): '
                  f'XOR-of-rows == 1 (0=1 contradiction): {ok}', flush=True)
            results.append({'name': f'cert_{mode}', 'verified': ok, 'cells': len(idxs)})

    print(f'\n{len(results)} runs complete')

if __name__ == '__main__':
    main()
