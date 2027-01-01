#!/usr/bin/env python3
"""Phase-0 Wave-6D exact invariant laboratory.

Pure stdlib. Exact int and fractions.Fraction only.
Deterministic: no RNG, no wall clock, no unordered iteration in output.
R4-safe: checked conditions are recorded, never stripped by optimization.
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import gcd


# ---------------------------------------------------------------------------
# Smith normal form (nonzero invariant factors, divisibility-ordered)
# ---------------------------------------------------------------------------

def _egcd(a, b):
    if b == 0:
        if a >= 0:
            return a, 1, 0
        return -a, -1, 0
    g, x, y = _egcd(b, a % b)
    return g, y, x - (a // b) * y


def smith_invariant_factors(rows, ncols):
    """Return the positive invariant factors d1 | d2 | ... of an integer matrix."""
    A = [list(map(int, r)) for r in rows]
    m = len(A)
    n = ncols
    if m == 0 or n == 0:
        return []
    t = 0
    facts = []
    while t < m and t < n:
        best = None
        for i in range(t, m):
            row = A[i]
            for j in range(t, n):
                v = row[j]
                if v != 0 and (best is None or abs(v) < best[0]):
                    best = (abs(v), i, j)
                    if abs(v) == 1:
                        break
            if best is not None and best[0] == 1:
                break
        if best is None:
            break
        _, i, j = best
        A[t], A[i] = A[i], A[t]
        if j != t:
            for r in A:
                r[t], r[j] = r[j], r[t]
        steps = 0
        while steps < 20000:
            steps += 1
            pivot = A[t][t]
            if pivot == 0:
                break
            cleared = True
            for i in range(t + 1, m):
                v = A[i][t]
                if v == 0:
                    continue
                cleared = False
                q = v // pivot
                if v == q * pivot:
                    ri = A[i]
                    rt = A[t]
                    for k in range(n):
                        ri[k] -= q * rt[k]
                else:
                    g, s, tt = _egcd(pivot, v)
                    rt = A[t][:]
                    ri = A[i][:]
                    A[t] = [s * rt[k] + tt * ri[k] for k in range(n)]
                    A[i] = [(pivot // g) * ri[k] - (v // g) * rt[k] for k in range(n)]
                    break
            if not cleared:
                continue
            pivot = A[t][t]
            row_cleared = True
            for j in range(t + 1, n):
                v = A[t][j]
                if v == 0:
                    continue
                row_cleared = False
                q = v // pivot
                if v == q * pivot:
                    for r in A:
                        r[j] -= q * r[t]
                else:
                    g, s, tt = _egcd(pivot, v)
                    ct = [A[r][t] for r in range(m)]
                    cj = [A[r][j] for r in range(m)]
                    for r in range(m):
                        A[r][t] = s * ct[r] + tt * cj[r]
                        A[r][j] = (pivot // g) * cj[r] - (v // g) * ct[r]
                    break
            if not row_cleared:
                continue
            pivot = A[t][t]
            bad = False
            for i in range(t + 1, m):
                ri = A[i]
                for j in range(t + 1, n):
                    if ri[j] % pivot != 0:
                        rt = A[t]
                        for k in range(n):
                            rt[k] += ri[k]
                        bad = True
                        break
                if bad:
                    break
            if not bad:
                break
        pivot = A[t][t]
        if pivot < 0:
            for j in range(n):
                A[t][j] = -A[t][j]
            pivot = -pivot
        if pivot:
            facts.append(pivot)
        t += 1
    changed = True
    while changed:
        changed = False
        for i in range(len(facts)):
            fi = facts[i]
            if fi == 0:
                continue
            for j in range(i + 1, len(facts)):
                if facts[j] % fi != 0:
                    g = gcd(fi, facts[j])
                    facts[j] = (fi // g) * facts[j]
                    facts[i] = g
                    fi = g
                    changed = True
    return facts


def _snf_self_check(failures):
    samples = [
        ([[2, 0], [0, 4]], 2, [2, 4]),
        ([[4, 2], [2, 2]], 2, [2, 2]),
        ([[6, 0], [0, 15]], 2, [3, 30]),
        ([[2, 4, 4], [-6, 6, 12], [10, -4, -16]], 3, [2, 6, 12]),
        ([[8, 4, 2], [0, 2, 2], [0, 0, 0]], 3, [2, 2]),
    ]
    for rows, ncols, expect in samples:
        got = smith_invariant_factors(rows, ncols)
        if got != expect:
            failures.append("snf-self %s got %s expect %s" % (rows, got, expect))


# ---------------------------------------------------------------------------
# World 1 — flip-translate braid solutions and charge-defect torsion
# ---------------------------------------------------------------------------

def flip_braid_holds(n, e, f):
    def apply(x, y):
        return (y + e) % n, (x + f) % n

    for x, y, z in product(range(n), repeat=3):
        a, b = apply(x, y)
        c, d = apply(b, z)
        e1, f1 = apply(a, c)
        left = (e1, f1, d)
        a, b = apply(y, z)
        c, d = apply(x, a)
        e1, f1 = apply(d, b)
        right = (c, e1, f1)
        if left != right:
            return False
    return True


def flip_is_involutive(n, e, f):
    s = (e + f) % n
    for x, y in product(range(n), repeat=2):
        x1, y1 = (y + e) % n, (x + f) % n
        x2, y2 = (y1 + e) % n, (x1 + f) % n
        if (x2, y2) != (x, y):
            return False
    return s == 0


def charge_torsion(n, e, f):
    seen = {}
    rows = []
    for x, y in product(range(n), repeat=2):
        x2 = (y + e) % n
        y2 = (x + f) % n
        row = [0] * n
        row[x2] += 1
        row[y2] += 1
        row[x] -= 1
        row[y] -= 1
        key = tuple(row)
        if any(row) and key not in seen:
            seen[key] = True
            rows.append(row)
    facts = smith_invariant_factors(rows, n)
    return tuple(d for d in facts if d > 1)


def predicted_tau(n, e, f):
    d = gcd(gcd(e, f), n)
    return gcd((e + f) // d, n // d)


def world1(failures, lines):
    mismatches = 0
    braid_fail = 0
    inv_mismatch = 0
    pairs = 0
    inv_count = 0
    tors_count = 0
    witnesses = [
        (5, 0, 0),
        (5, 1, 4),
        (5, 1, 1),
        (6, 2, 4),
        (8, 2, 2),
        (8, 1, 1),
        (12, 3, 9),
        (12, 4, 4),
        (4, 1, 1),
        (7, 3, 4),
        (9, 3, 3),
        (11, 1, 1),
    ]
    witness_rows = []
    for n in range(4, 13):
        for e, f in product(range(n), repeat=2):
            pairs += 1
            if not flip_braid_holds(n, e, f):
                braid_fail += 1
            inv = flip_is_involutive(n, e, f)
            alg_inv = (e + f) % n == 0
            if inv != alg_inv:
                inv_mismatch += 1
            if inv:
                inv_count += 1
            tau = predicted_tau(n, e, f)
            tors = charge_torsion(n, e, f)
            expect = tuple() if tau == 1 else (tau,)
            if tors != expect:
                mismatches += 1
                if mismatches <= 5:
                    failures.append(
                        "W1 torsion n=%d e=%d f=%d got %s expect %s" % (n, e, f, tors, expect)
                    )
            elif tors:
                tors_count += 1
            if (n, e, f) in witnesses:
                witness_rows.append((n, e, f, int(alg_inv), tau, tors))
    # Nearby non-braid affine map, minimal witness that the law is not "any affine shear".
    n_bad, e_bad, f_bad = 5, 1, 0

    def bad_apply(x, y):
        return (y + e_bad) % n_bad, (2 * x + f_bad) % n_bad

    bad_braid = True
    bad_triple = None
    for x, y, z in product(range(n_bad), repeat=3):
        a, b = bad_apply(x, y)
        c, d = bad_apply(b, z)
        e1, f1 = bad_apply(a, c)
        left = (e1, f1, d)
        a, b = bad_apply(y, z)
        c, d = bad_apply(x, a)
        e1, f1 = bad_apply(d, b)
        right = (c, e1, f1)
        if left != right:
            bad_braid = False
            bad_triple = (x, y, z, left, right)
            break
    if bad_braid:
        failures.append("W1 expected non-braid witness to fail braid")
    lines.append("W1 flip-braid family r(x,y)=(y+e, x+f) on Z/nZ, n=4..12")
    lines.append(
        "W1 pairs=%d braid_failures=%d involution_mismatches=%d torsion_mismatches=%d"
        % (pairs, braid_fail, inv_mismatch, mismatches)
    )
    lines.append("W1 involutive_pairs=%d torsion_pairs=%d" % (inv_count, tors_count))
    lines.append("W1 witness n e f involutive tau torsion")
    for n, e, f, inv, tau, tors in witness_rows:
        lines.append(
            "W1-row %d %d %d %d %d %s" % (n, e, f, inv, tau, ",".join(str(t) for t in tors) or "-")
        )
    if bad_triple is not None:
        x, y, z, left, right = bad_triple
        lines.append(
            "W1 nonbraid-witness s(x,y)=(y+1, 2x) mod 5 triple=(%d,%d,%d) left=%s right=%s"
            % (x, y, z, left, right)
        )
    # Conjugation solution on S3: non-involutive, torsion-free charge defect.
    # Elements are permutations of {0,1,2} in lex order.
    elems = list(product(range(3), repeat=3))
    elems = [p for p in elems if len(set(p)) == 3]
    # product() order is lexicographic already.
    idx = {p: i for i, p in enumerate(elems)}

    def mul_perm(a, b):
        return tuple(a[b[i]] for i in range(3))

    op = [[idx[mul_perm(elems[i], elems[j])] for j in range(6)] for i in range(6)]
    inv = [0] * 6
    ident = (0, 1, 2)
    for i, eperm in enumerate(elems):
        for j, fperm in enumerate(elems):
            if mul_perm(eperm, fperm) == ident:
                inv[i] = j
                break

    def r_conj(x, y):
        yinv = inv[y]
        second = op[op[yinv][x]][y]
        return y, second

    images = [r_conj(x, y) for x in range(6) for y in range(6)]
    bijective = len(set(images)) == 36
    noninv = False
    for x, y in product(range(6), repeat=2):
        a, b = r_conj(x, y)
        c, d = r_conj(a, b)
        if (c, d) != (x, y):
            noninv = True
            break
    braid_ok = True
    for x, y, z in product(range(6), repeat=3):
        a, b = r_conj(x, y)
        c, d = r_conj(b, z)
        e1, f1 = r_conj(a, c)
        left = (e1, f1, d)
        a, b = r_conj(y, z)
        c, d = r_conj(x, a)
        e1, f1 = r_conj(d, b)
        right = (c, e1, f1)
        if left != right:
            braid_ok = False
            break
    rows = []
    seen = {}
    for x, y in product(range(6), repeat=2):
        x2, y2 = r_conj(x, y)
        row = [0] * 6
        row[x2] += 1
        row[y2] += 1
        row[x] -= 1
        row[y] -= 1
        key = tuple(row)
        if any(row) and key not in seen:
            seen[key] = True
            rows.append(row)
    tors = tuple(d for d in smith_invariant_factors(rows, 6) if d > 1)
    if not (bijective and noninv and braid_ok and tors == tuple()):
        failures.append(
            "W1 S3 conjugation bijective=%s noninv=%s braid=%s tors=%s"
            % (bijective, noninv, braid_ok, tors)
        )
    lines.append(
        "W1 S3-conjugation bijective=%d noninvolutive=%d braid=%d torsion=%s"
        % (int(bijective), int(noninv), int(braid_ok), ",".join(str(t) for t in tors) or "-")
    )
    if braid_fail or inv_mismatch or mismatches:
        failures.append(
            "W1 totals braid_fail=%d inv_mismatch=%d torsion_mismatch=%d"
            % (braid_fail, inv_mismatch, mismatches)
        )


# ---------------------------------------------------------------------------
# World 2 — reversible lattice quadratic charges
# ---------------------------------------------------------------------------

def _mul_poly(p, q):
    out = defaultdict(int)
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            out[tuple(sorted(m1 + m2))] += c1 * c2
    return {m: c for m, c in out.items() if c}


def _vp_family(i, n, kind, alpha, beta):
    """v'_i as a polynomial in commuting indeterminates (not idempotent)."""
    left = ("v", (i - 1) % n)
    right = ("v", (i + 1) % n)
    acc = {(("u", i),): -1}
    if kind == "prod":
        acc[(left, right)] = acc.get((left, right), 0) + 1
    elif kind == "sq":
        acc[(left, left)] = acc.get((left, left), 0) + 1
        acc[(right, right)] = acc.get((right, right), 0) + 1
    elif kind == "lin":
        acc[(left,)] = acc.get((left,), 0) + 1
        acc[(right,)] = acc.get((right,), 0) + 1
    elif kind == "pencil":
        # -u + alpha*(left+right) + beta*left*right
        if alpha:
            acc[(left,)] = acc.get((left,), 0) + alpha
            acc[(right,)] = acc.get((right,), 0) + alpha
        if beta:
            acc[(left, right)] = acc.get((left, right), 0) + beta
    elif kind == "asym":
        far = ("v", (i + 2) % n)
        acc[(left, far)] = acc.get((left, far), 0) + 1
    elif kind == "cubeprod":
        acc[(left, left, right)] = acc.get((left, left, right), 0) + 1
    elif kind == "sqlin":
        acc[(left, left)] = acc.get((left, left), 0) + 1
        acc[(right, right)] = acc.get((right, right), 0) + 1
        acc[(left,)] = acc.get((left,), 0) + alpha
        acc[(right,)] = acc.get((right,), 0) + alpha
    else:
        raise ValueError(kind)
    # normalize keys
    out = {}
    for m, c in acc.items():
        if c == 0:
            continue
        key = tuple(sorted(m))
        out[key] = out.get(key, 0) + c
    return {m: c for m, c in out.items() if c}


def _image_var(var, vps):
    tag, i = var
    if tag == "u":
        return {(("v", i),): 1}
    return vps[i]


def quadratic_kernel_dim_exact(n, kind, alpha=0, beta=1):
    """Exact rational rank of the full quadratic charge-defect matrix."""
    vps = [_vp_family(i, n, kind, alpha, beta) for i in range(n)]
    pcount = 0
    index = {}
    for tag in ("uu", "vv"):
        for i in range(n):
            for j in range(i, n):
                index[(tag, i, j)] = pcount
                pcount += 1
    for i in range(n):
        for j in range(n):
            index[("uv", i, j)] = pcount
            pcount += 1
    rows = defaultdict(lambda: [0] * pcount)

    def add(mon, col, scale):
        if scale:
            rows[mon][col] += scale

    for i in range(n):
        for j in range(i, n):
            col = index[("uu", i, j)]
            add(tuple(sorted((("v", i), ("v", j)))), col, 1)
            add(tuple(sorted((("u", i), ("u", j)))), col, -1)
    for i in range(n):
        for j in range(i, n):
            col = index[("vv", i, j)]
            for mon, c in _mul_poly(vps[i], vps[j]).items():
                add(mon, col, c)
            add(tuple(sorted((("v", i), ("v", j)))), col, -1)
    for i in range(n):
        for j in range(n):
            col = index[("uv", i, j)]
            for mon, c in _mul_poly({(("v", i),): 1}, vps[j]).items():
                add(mon, col, c)
            add(tuple(sorted((("u", i), ("v", j)))), col, -1)
    matrix = [[Fraction(c) for c in r] for r in rows.values() if any(r)]
    nrows = len(matrix)
    rank = 0
    row_i = 0
    for col in range(pcount):
        piv = None
        for i in range(row_i, nrows):
            if matrix[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        matrix[row_i], matrix[piv] = matrix[piv], matrix[row_i]
        pv = matrix[row_i][col]
        for j in range(col, pcount):
            matrix[row_i][j] /= pv
        for i in range(nrows):
            if i == row_i or matrix[i][col] == 0:
                continue
            factor = matrix[i][col]
            for j in range(col, pcount):
                matrix[i][j] -= factor * matrix[row_i][j]
        rank += 1
        row_i += 1
        if row_i == nrows:
            break
    return pcount - rank


def charge_polynomial(n, terms):
    """terms: list of (coeff, var_a, var_b). Returns square-free-NOT poly dict (commuting, powers kept)."""
    acc = defaultdict(int)
    for coeff, a, b in terms:
        acc[tuple(sorted((a, b)))] += coeff
    return {m: c for m, c in acc.items() if c}


def substituted_charge(n, kind, terms, alpha=0, beta=1):
    vps = [_vp_family(i, n, kind, alpha, beta) for i in range(n)]
    acc = defaultdict(int)
    for coeff, a, b in terms:
        pa = _image_var(a, vps)
        pb = _image_var(b, vps)
        prod = _mul_poly(pa, pb)
        for mon, c in prod.items():
            acc[mon] += coeff * c
    return {m: c for m, c in acc.items() if c}


def poly_is_zero(poly):
    return all(c == 0 for c in poly.values())


def poly_sub(p, q):
    acc = defaultdict(int)
    for m, c in p.items():
        acc[m] += c
    for m, c in q.items():
        acc[m] -= c
    return {m: c for m, c in acc.items() if c}


def q_shift3_terms(n):
    """Q = sum_i (u_i v_{i+3} - u_{i+3} v_i)."""
    terms = []
    for i in range(n):
        terms.append((1, ("u", i), ("v", (i + 3) % n)))
        terms.append((-1, ("u", (i + 3) % n), ("v", i)))
    return terms


def diameter_terms(n, coeffs):
    """sum_{a=0}^{n/2 something} coeffs[a] * (u_a v_{a+n/2} - u_{a+n/2} v_a) for N=6, shift 3."""
    terms = []
    shift = 3
    for a, coeff in coeffs:
        terms.append((coeff, ("u", a), ("v", (a + shift) % n)))
        terms.append((-coeff, ("u", (a + shift) % n), ("v", a)))
    return terms


def q_even_terms(n, tag):
    terms = []
    half = n // 2
    for i in range(n):
        for j in range(half):
            sign = 1 if j % 2 == 0 else -1
            terms.append((sign, (tag, i), (tag, (i + 2 * j) % n)))
    return terms


def q_uv_terms(n):
    terms = []
    for i in range(n):
        for k in range(n):
            if k % 4 == 1:
                sign = -1
            elif k % 4 == 3:
                sign = 1
            else:
                continue
            terms.append((sign, ("u", i), ("v", (i + k) % n)))
    return terms


def world2(failures, lines):
    lines.append("W2 quadratic charge dimension of the full degree-2 module")
    lines.append("W2 columns: N prod sq lin sqlin(alpha=1)")
    for n in range(4, 17):
        d_prod = quadratic_kernel_dim_exact(n, "prod")
        d_sq = quadratic_kernel_dim_exact(n, "sq")
        d_lin = quadratic_kernel_dim_exact(n, "lin")
        d_sqlin = quadratic_kernel_dim_exact(n, "sqlin", alpha=1)
        lines.append("W2-dim %d %d %d %d %d" % (n, d_prod, d_sq, d_lin, d_sqlin))
        expect_prod = 4 if n == 4 else (2 if n == 6 else 1)
        expect_sq = 4 if n % 4 == 0 else 0
        if d_prod != expect_prod:
            failures.append("W2 prod dim N=%d got %d expect %d" % (n, d_prod, expect_prod))
        if d_sq != expect_sq:
            failures.append("W2 sq dim N=%d got %d expect %d" % (n, d_sq, expect_sq))
        if d_sqlin != expect_sq:
            failures.append("W2 sqlin dim N=%d got %d expect %d" % (n, d_sqlin, expect_sq))
        if n >= 5 and d_lin <= d_sq:
            failures.append("W2 linear control did not exceed square wall at N=%d" % n)
        expect_lin = (2 * n - 2) if n % 2 == 0 else (2 * n - 1)
        if d_lin != expect_lin:
            failures.append("W2 linear dim N=%d got %d expect %d" % (n, d_lin, expect_lin))

    # Explicit product charge Q conserved for every pencil (alpha, beta), identically 0 iff 6|n? 
    # Q vanishes identically iff n divides 6.
    lines.append("W2 pencil conservation of Q=sum_i(u_i*v_{i+3}-u_{i+3}*v_i)")
    for alpha, beta in ((0, 1), (1, 1), (2, -3), (5, 0), (0, 2)):
        for n in range(4, 17):
            terms = q_shift3_terms(n)
            raw = charge_polynomial(n, terms)
            image = substituted_charge(n, "pencil", terms, alpha=alpha, beta=beta)
            defect = poly_sub(image, raw)
            identical = poly_is_zero(raw)
            conserved = poly_is_zero(defect)
            expect_identical = n in (1, 2, 3, 6) or (n != 0 and 6 % n == 0)
            # For n>=4, 6%n==0 iff n|6 iff n=6.
            expect_identical = n == 6
            if identical != expect_identical or not conserved:
                failures.append(
                    "W2 Q pencil a=%d b=%d N=%d identical=%s conserved=%s"
                    % (alpha, beta, n, identical, conserved)
                )
        lines.append("W2-pencil alpha=%d beta=%d conserved_on_4_to_16=1" % (alpha, beta))

    # N=6 hidden charges
    for coeffs, name in (
        (((0, 1), (1, 1)), "D0+D1"),
        (((0, 1), (2, -1)), "D0-D2"),
        (((0, 1),), "D0"),
    ):
        terms = diameter_terms(6, coeffs)
        raw = charge_polynomial(6, terms)
        image = substituted_charge(6, "prod", terms)
        defect = poly_sub(image, raw)
        conserved = poly_is_zero(defect)
        lines.append(
            "W2-N6 %s identical0=%d conserved=%d"
            % (name, int(poly_is_zero(raw)), int(conserved))
        )
        if name == "D0" and conserved:
            failures.append("W2 D0 alone should not be conserved at N=6")
        if name != "D0" and (not conserved or poly_is_zero(raw)):
            failures.append("W2 %s failed at N=6" % name)

    # Square charges
    lines.append("W2 square-family explicit charges")
    for n in range(4, 17):
        terms = q_even_terms(n, "u") + q_even_terms(n, "v")
        raw = charge_polynomial(n, terms)
        image = substituted_charge(n, "sq", terms)
        defect = poly_sub(image, raw)
        uv_terms = q_uv_terms(n)
        raw_uv = charge_polynomial(n, uv_terms)
        image_uv = substituted_charge(n, "sq", uv_terms)
        defect_uv = poly_sub(image_uv, raw_uv)
        cons = poly_is_zero(defect)
        cons_uv = poly_is_zero(defect_uv)
        nontrivial = not poly_is_zero(raw)
        nontrivial_uv = not poly_is_zero(raw_uv)
        lines.append(
            "W2-sqcharge N=%d Qeven_conserved=%d Qeven_nontrivial=%d Quv_conserved=%d Quv_nontrivial=%d"
            % (n, int(cons), int(nontrivial), int(cons_uv), int(nontrivial_uv))
        )
        if n % 4 == 0:
            if not (cons and cons_uv and nontrivial and nontrivial_uv):
                failures.append("W2 square charges failed to be nontrivial and conserved at N=%d" % n)
        else:
            if cons or cons_uv:
                # Conservation of these particular formulas is claimed only when 4|N.
                # If one of them happens to be conserved for another N, record it only when nontrivial.
                if (cons and nontrivial) or (cons_uv and nontrivial_uv):
                    failures.append("W2 unexpected square-charge conservation at N=%d" % n)

    lines.append("W2 asymmetric product v_{i-1}*v_{i+2} and cubic product v_{i-1}^2*v_{i+1}")
    lines.append("W2 columns: N asym cubeprod")
    for n in range(4, 17):
        d_asym = quadratic_kernel_dim_exact(n, "asym")
        d_cube = quadratic_kernel_dim_exact(n, "cubeprod")
        lines.append("W2-couple %d %d %d" % (n, d_asym, d_cube))
        expect_asym = 9 if n == 6 else 0
        if d_asym != expect_asym:
            failures.append("W2 asym dim N=%d got %d expect %d" % (n, d_asym, expect_asym))
        if d_cube != 0:
            failures.append("W2 cubeprod dim N=%d got %d" % (n, d_cube))
    # The symmetric Wronskian is conserved for the quadratic product and fails for the cubic product.
    terms = q_shift3_terms(5)
    raw = charge_polynomial(5, terms)
    defect_cube = poly_sub(substituted_charge(5, "cubeprod", terms), raw)
    if poly_is_zero(raw) or poly_is_zero(defect_cube):
        failures.append("W2 cubic product did not kill Q at N=5")
    lines.append(
        "W2-Qkill N=5 prod_conserved=%d cube_conserved=%d"
        % (
            int(poly_is_zero(poly_sub(substituted_charge(5, "prod", terms), raw))),
            int(poly_is_zero(defect_cube)),
        )
    )
    asym_basis = _asym_n6_basis()
    indep = _quadratic_term_rank(6, asym_basis)
    lines.append("W2-asymN6 basis=%d independent=%d" % (len(asym_basis), indep))
    if len(asym_basis) != 9 or indep != 9:
        failures.append("W2 asym N=6 basis is not a 9-frame")
    for name, terms in asym_basis:
        raw = charge_polynomial(6, terms)
        defect = poly_sub(substituted_charge(6, "asym", terms), raw)
        ok = (not poly_is_zero(raw)) and poly_is_zero(defect)
        lines.append("W2-asymN6 %s nontrivial=%d conserved=%d" % (name, int(not poly_is_zero(raw)), int(poly_is_zero(defect))))
        if not ok:
            failures.append("W2 asym charge %s failed" % name)


def _diameter_product(tag_a, a, tag_b, b):
    """Coefficient list of (z_a - z_{a+3})(w_b - w_{b+3}) on N=6."""
    return [
        (1, (tag_a, a), (tag_b, b)),
        (-1, (tag_a, a), (tag_b, (b + 3) % 6)),
        (-1, (tag_a, (a + 3) % 6), (tag_b, b)),
        (1, (tag_a, (a + 3) % 6), (tag_b, (b + 3) % 6)),
    ]


def _asym_n6_basis():
    charges = []
    for a in range(3):
        terms = _diameter_product("u", a, "u", a) + _diameter_product("v", a, "v", a)
        charges.append(("sq%d" % a, terms))
    for a, b in ((0, 1), (0, 2), (1, 2)):
        terms = _diameter_product("u", a, "u", b) + _diameter_product("v", a, "v", b)
        charges.append(("prod%d%d" % (a, b), terms))
    for a, b in ((0, 1), (0, 2), (1, 2)):
        terms = _diameter_product("u", a, "v", b) + [
            (-c, x, y) for (c, x, y) in _diameter_product("u", b, "v", a)
        ]
        charges.append(("minor%d%d" % (a, b), terms))
    return charges


def _quadratic_term_rank(n, named_terms):
    index = {}
    cols = []
    for tag in ("uu", "vv"):
        for i in range(n):
            for j in range(i, n):
                index[(tag, i, j)] = len(cols)
                cols.append((tag, i, j))
    for i in range(n):
        for j in range(n):
            index[("uv", i, j)] = len(cols)
            cols.append(("uv", i, j))
    pcount = len(cols)
    matrix = []
    for _name, terms in named_terms:
        row = [0] * pcount
        for coef, left, right in terms:
            lt, li = left
            rt, ri = right
            if lt == "u" and rt == "u":
                a, b = (li, ri) if li <= ri else (ri, li)
                row[index[("uu", a, b)]] += coef
            elif lt == "v" and rt == "v":
                a, b = (li, ri) if li <= ri else (ri, li)
                row[index[("vv", a, b)]] += coef
            elif lt == "u" and rt == "v":
                row[index[("uv", li, ri)]] += coef
            elif lt == "v" and rt == "u":
                row[index[("uv", ri, li)]] += coef
            else:
                raise ValueError("bad variable tag")
        matrix.append([Fraction(c) for c in row])
    nrows = len(matrix)
    rank = 0
    row_i = 0
    for col in range(pcount):
        piv = None
        for i in range(row_i, nrows):
            if matrix[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        matrix[row_i], matrix[piv] = matrix[piv], matrix[row_i]
        pv = matrix[row_i][col]
        for j in range(col, pcount):
            matrix[row_i][j] /= pv
        for i in range(nrows):
            if i == row_i or matrix[i][col] == 0:
                continue
            factor = matrix[i][col]
            for j in range(col, pcount):
                matrix[i][j] -= factor * matrix[row_i][j]
        rank += 1
        row_i += 1
        if row_i == nrows:
            break
    return rank


# ---------------------------------------------------------------------------
# World 3 — symplectic polynomial maps over F_p
# ---------------------------------------------------------------------------

def primes_between(lo, hi):
    sieve = [True] * (hi + 1)
    sieve[0] = False
    sieve[1] = False
    p = 2
    while p * p <= hi:
        if sieve[p]:
            for q in range(p * p, hi + 1, p):
                sieve[q] = False
        p += 1
    return [i for i in range(lo, hi + 1) if sieve[i]]


def iter_map(p, c, x, y):
    return y % p, (-x + (y * y + c)) % p


def period_profile(p, c):
    """Return (fix1, fix2, exact_period4_points) for f(y)=y^2+c."""
    n = p * p
    seen = [False] * n

    def enc(x, y):
        return x * p + y

    fix1 = 0
    fix2 = 0
    exact4 = 0
    for s0 in range(n):
        if seen[s0]:
            continue
        x, y = divmod(s0, p)
        trail = []
        while not seen[enc(x, y)]:
            seen[enc(x, y)] = True
            trail.append((x, y))
            x, y = iter_map(p, c, x, y)
        length = len(trail)
        if length == 1:
            fix1 += 1
            fix2 += 1
        elif length == 2:
            fix2 += 2
        elif length == 4:
            exact4 += 4
    return fix1, fix2, exact4


def integral_dim_deg2(p, fcoeffs):
    """Dimension, including constants, of total-degree <=2 polynomial integrals of T."""
    # Basis: 1, x, y, x^2, xy, y^2.
    mons = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    # f(y) = sum fcoeffs[k] y^k. Track output up to degree 2*deg(f), cap 8.
    df = 0
    for k, c in enumerate(fcoeffs):
        if c % p:
            df = k
    outdeg = max(2, 2 * df)

    def compose(a, b):
        # y^a * (-x + f(y))^b , truncated at total degree outdeg.
        base = {(1, 0): (p - 1) % p}
        for k, c in enumerate(fcoeffs):
            if c % p == 0:
                continue
            base[(0, k)] = (base.get((0, k), 0) + c) % p
        # power
        res = {(0, 0): 1}
        pow_b = b
        cur = dict(base)
        while pow_b:
            if pow_b & 1:
                nxt = {}
                for (e1, f1), c1 in res.items():
                    for (e2, f2), c2 in cur.items():
                        ne, nf = e1 + e2, f1 + f2
                        if ne + nf <= outdeg:
                            nxt[(ne, nf)] = (nxt.get((ne, nf), 0) + c1 * c2) % p
                res = {m: c for m, c in nxt.items() if c}
            nxt = {}
            for (e1, f1), c1 in cur.items():
                for (e2, f2), c2 in cur.items():
                    ne, nf = e1 + e2, f1 + f2
                    if ne + nf <= outdeg:
                        nxt[(ne, nf)] = (nxt.get((ne, nf), 0) + c1 * c2) % p
            cur = {m: c for m, c in nxt.items() if c}
            pow_b >>= 1
        out = {}
        for (ex, ey), c in res.items():
            ney = ey + a
            if ex + ney <= outdeg:
                out[(ex, ney)] = (out.get((ex, ney), 0) + c) % p
        return out

    acc = defaultdict(lambda: [0] * len(mons))
    for j, (a, b) in enumerate(mons):
        comp = compose(a, b)
        if a + b <= outdeg:
            comp[(a, b)] = (comp.get((a, b), 0) - 1) % p
        for mon, c in comp.items():
            if c % p:
                acc[mon][j] = (acc[mon][j] + c) % p
    matrix = [row[:] for row in acc.values() if any(row)]
    rank = 0
    row_i = 0
    nrows = len(matrix)
    for col in range(len(mons)):
        piv = None
        for i in range(row_i, nrows):
            if matrix[i][col] % p:
                piv = i
                break
        if piv is None:
            continue
        matrix[row_i], matrix[piv] = matrix[piv], matrix[row_i]
        inv = pow(matrix[row_i][col], -1, p)
        for j in range(col, len(mons)):
            matrix[row_i][j] = matrix[row_i][j] * inv % p
        for i in range(nrows):
            if i == row_i or matrix[i][col] % p == 0:
                continue
            factor = matrix[i][col] % p
            for j in range(col, len(mons)):
                matrix[i][j] = (matrix[i][j] - factor * matrix[row_i][j]) % p
        rank += 1
        row_i += 1
        if row_i == nrows:
            break
    return len(mons) - rank


def world3(failures, lines):
    plist = primes_between(5, 47)
    lines.append("W3 T(x,y)=(y, -x+y^2+c) over F_p")
    lines.append("W3 columns: p pmod3 fix1 fix2 exact4points for c=0, and exact4points for c=1")
    c1_hits = []
    for p in plist:
        fix1, fix2, exact4 = period_profile(p, 0)
        _, _, exact4_c1 = period_profile(p, 1)
        lines.append(
            "W3-row %d %d %d %d %d %d" % (p, p % 3, fix1, fix2, exact4, exact4_c1)
        )
        if fix1 != 2:
            failures.append("W3 fix1 p=%d got %d" % (p, fix1))
        expect2 = 4 if p % 3 == 1 else 2
        if fix2 != expect2:
            failures.append("W3 fix2 p=%d got %d expect %d" % (p, fix2, expect2))
        if exact4 != 0:
            failures.append("W3 unexpected 4-cycle for y^2 at p=%d count %d" % (p, exact4))
        if exact4_c1:
            c1_hits.append(p)
    if not c1_hits:
        failures.append("W3 c=1 never produced a 4-cycle")
    lines.append("W3 c=1 primes_with_4cycle=%s" % ",".join(str(p) for p in c1_hits))
    # Explicit 2-cycle witness when p % 3 == 1: build zeta by testing.
    lines.append("W3 2-cycle witnesses for p=1 mod 3")
    for p in plist:
        if p % 3 != 1:
            continue
        zeta = None
        for z in range(p):
            if (z * z + z + 1) % p == 0 and z % p != 1:
                zeta = z
                break
        if zeta is None:
            failures.append("W3 no primitive cube root mod %d" % p)
            continue
        pt = ( (2 * zeta) % p, (2 * zeta * zeta) % p )
        pt2 = iter_map(p, 0, pt[0], pt[1])
        pt3 = iter_map(p, 0, pt2[0], pt2[1])
        if pt2 == pt or pt3 != pt:
            failures.append("W3 2-cycle witness failed at p=%d zeta=%d" % (p, zeta))
        if p in (7, 13, 19):
            lines.append(
                "W3-cycle p=%d zeta=%d orbit=(%d,%d)->(%d,%d)"
                % (p, zeta, pt[0], pt[1], pt2[0], pt2[1])
            )
    lines.append("W3 degree<=2 polynomial integral dimension (includes constants)")
    for name, coeffs in (
        ("y", [0, 1]),
        ("2y", [0, 2]),
        ("y^2", [0, 0, 1]),
        ("y^3", [0, 0, 0, 1]),
    ):
        dims = []
        for p in plist:
            # reduce coeffs mod p
            fc = [c % p for c in coeffs]
            dims.append(integral_dim_deg2(p, fc))
        lines.append("W3-int %s %s" % (name, ",".join(str(d) for d in dims)))
        if name == "y":
            if any(d < 2 for d in dims):
                failures.append("W3 linear f=y lost its quadratic integral")
        if name == "y^2":
            if any(d != 1 for d in dims):
                failures.append("W3 y^2 integral dim not constantly 1: %s" % dims)
    _cubic_period_wall(failures, lines, plist)


def _exact4_cubic(p, c):
    seen = [False] * (p * p)
    exact = 0
    for s0 in range(p * p):
        if seen[s0]:
            continue
        x, y = divmod(s0, p)
        length = 0
        while not seen[x * p + y]:
            seen[x * p + y] = True
            length += 1
            x, y = y, (-x + (y * y * y + c)) % p
        if length == 4:
            exact += 4
    return exact


def _cubic_orbit(p):
    zeta = None
    for z in range(p):
        if (z * z + z + 1) % p == 0 and z != 1:
            zeta = z
            break
    if zeta is None:
        return None
    target = pow(zeta, 2, p)
    y = None
    for cand in range(1, p):
        if pow(cand, 8, p) == target:
            y = cand
            break
    if y is None:
        return None
    A = (-pow(zeta, 2, p) * pow(y, 3, p)) % p
    x = (pow(zeta, 2, p) * A) % p
    orbit = [(x, y)]
    cx, cy = x, y
    for _ in range(4):
        cx, cy = cy, (-cx + pow(cy, 3, p)) % p
        orbit.append((cx, cy))
    return zeta, orbit


def _cubic_period_wall(failures, lines, plist):
    lines.append("W3 cubic f(y)=y^3+c exact period-4 point counts")
    expected_holes = {
        7: [],
        13: [],
        19: [],
        31: [15, 16],
        37: [],
        43: [3, 5, 38, 40],
    }
    for p in plist:
        zeros = []
        c0 = None
        for c in range(p):
            exact = _exact4_cubic(p, c)
            if c == 0:
                c0 = exact
            if exact == 0:
                zeros.append(c)
        lines.append(
            "W3-cubic p=%d mod3=%d c0=%d zero_c=%s"
            % (p, p % 3, c0, ",".join(str(c) for c in zeros))
        )
        if p % 3 == 2:
            if zeros != list(range(p)) or c0 != 0:
                failures.append("W3 cubic period-4 ban failed at p=%d" % p)
        else:
            built = _cubic_orbit(p)
            if built is None:
                failures.append("W3 cubic construction missing at p=%d" % p)
            else:
                zeta, orbit = built
                if orbit[4] != orbit[0] or len(set(orbit[:4])) != 4:
                    failures.append("W3 cubic orbit not exact 4 at p=%d" % p)
                if p == 7:
                    lines.append(
                        "W3-cubic-orbit p=7 zeta=%d %s"
                        % (
                            zeta,
                            "->".join("(%d,%d)" % pt for pt in orbit[:4]),
                        )
                    )
            if c0 == 0:
                failures.append("W3 cubic c=0 has no period 4 at p=%d" % p)
            if p in expected_holes and zeros != expected_holes[p]:
                failures.append(
                    "W3 cubic holes p=%d got %s" % (p, zeros)
                )


def _content_facts(n, rmap):
    rows = []
    seen = set()
    for x, y in product(range(n), repeat=2):
        f, g = rmap(x, y)
        row = [0] * n
        row[x] -= 1
        row[y] -= 1
        row[f] += 1
        row[g] += 1
        if any(row):
            key = tuple(row)
            if key not in seen:
                seen.add(key)
                rows.append(row)
    return tuple(smith_invariant_factors(rows, n))


def _torsion_of(facts):
    return tuple(d for d in facts if d > 1)


def _models_for(n):
    """Concrete groups of order n sharing identity 0. Returns (name, mul, inv)."""
    out = []

    def add_cyclic(name):
        def mul(a, b):
            return (a + b) % n
        def inv(a):
            return (-a) % n
        out.append((name, mul, inv))

    if n == 6:
        add_cyclic("Z6")
        elems = list(permutations(range(3)))
        index = {g: i for i, g in enumerate(elems)}

        def smul(a, b):
            pa, pb = elems[a], elems[b]
            return index[tuple(pa[pb[i]] for i in range(3))]

        def sinv(a):
            pa = elems[a]
            img = [0, 0, 0]
            for i, v in enumerate(pa):
                img[v] = i
            return index[tuple(img)]

        out.append(("S3", smul, sinv))
        return out
    if n != 8:
        return out
    add_cyclic("Z8")

    def mul_z4z2(a, b):
        x1, y1 = divmod(a, 4)
        x2, y2 = divmod(b, 4)
        return ((x1 + x2) % 2) * 4 + (y1 + y2) % 4

    def inv_z4z2(a):
        x, y = divmod(a, 4)
        return ((-x) % 2) * 4 + ((-y) % 4)

    out.append(("Z4xZ2", mul_z4z2, inv_z4z2))

    def mul_v(a, b):
        return a ^ b

    def inv_v(a):
        return a

    out.append(("Z2^3", mul_v, inv_v))

    def mul_d4(a, b):
        k1, s1 = a % 4, a // 4
        k2, s2 = b % 4, b // 4
        if s1 == 0:
            return ((k1 + k2) % 4) + 4 * s2
        return ((k1 - k2) % 4) + 4 * (1 - s2)

    def inv_d4(a):
        k, s = a % 4, a // 4
        if s == 0:
            return (-k) % 4
        return k + 4

    out.append(("D4", mul_d4, inv_d4))
    prod = (
        ((0, 0), (0, 1), (0, 2), (0, 3)),
        ((0, 1), (1, 0), (0, 3), (1, 2)),
        ((0, 2), (1, 3), (1, 0), (0, 1)),
        ((0, 3), (0, 2), (1, 1), (1, 0)),
    )

    def mul_q8(a, b):
        sa, ia = divmod(a, 4)
        sb, ib = divmod(b, 4)
        sc, ic = prod[ia][ib]
        return ((sa ^ sb ^ sc) * 4) + ic

    def inv_q8(a):
        s, i = divmod(a, 4)
        if i == 0:
            return a
        return ((s ^ 1) * 4) + i

    out.append(("Q8", mul_q8, inv_q8))
    return out


def _brace_flags(n, rmap):
    images = set()
    inv = True
    f_by_y = {}
    g_by_x = {}
    for x, y in product(range(n), repeat=2):
        a, b = rmap(x, y)
        images.add((a, b))
        if rmap(a, b) != (x, y):
            inv = False
        f_by_y.setdefault(y, set()).add(a)
        g_by_x.setdefault(x, set()).add(b)
    ly = all(len(s) == 1 for s in f_by_y.values()) and all(len(s) == 1 for s in g_by_x.values())
    return inv, ly, len(images) == n * n


def _braid_holds_map(n, rmap):
    for x, y, z in product(range(n), repeat=3):
        a, b = rmap(x, y)
        c, d = rmap(b, z)
        e1, f1 = rmap(a, c)
        left = (e1, f1, d)
        a, b = rmap(y, z)
        c, d = rmap(x, a)
        e1, f1 = rmap(d, b)
        if (c, e1, f1) != left:
            return False
    return True


def _census(n):
    """Return (axiom_hits, braid_hits, buckets, first_witness_by_pair)."""
    models = _models_for(n)
    buckets = {}
    axiom_hits = 0
    braid_hits = 0
    witness = {}
    for add_name, add, add_inv in models:
        for circ_name, circ, circ_inv in models:
            for perm in permutations(range(1, n)):
                phi = [0] * n
                phi[0] = 0
                for src, dst in zip(range(1, n), perm):
                    phi[src] = dst
                iphi = [0] * n
                for src, dst in enumerate(phi):
                    iphi[dst] = src

                def omul(a, b, phi=phi, iphi=iphi, circ=circ):
                    return phi[circ(iphi[a], iphi[b])]

                def oinv(a, phi=phi, iphi=iphi, circ_inv=circ_inv):
                    return phi[circ_inv(iphi[a])]

                good = True
                for a, b, c in product(range(n), repeat=3):
                    left = omul(a, add(b, c))
                    right = add(add(omul(a, b), add_inv(a)), omul(a, c))
                    if left != right:
                        good = False
                        break
                if not good:
                    continue
                axiom_hits += 1

                def rmap(a, b, add=add, add_inv=add_inv, omul=omul, oinv=oinv):
                    u = add(add_inv(a), omul(a, b))
                    v = omul(oinv(u), omul(a, b))
                    return (u, v)

                if not _braid_holds_map(n, rmap):
                    continue
                braid_hits += 1
                inv, ly, bi = _brace_flags(n, rmap)
                facts = _content_facts(n, rmap)
                tors = _torsion_of(facts)
                free = n - len(facts)
                if bi:
                    table = {rmap(x, y): (x, y) for x, y in product(range(n), repeat=2)}

                    def rinv(a, b, table=table):
                        return table[(a, b)]

                    inv_facts = _content_facts(n, rinv)
                else:
                    inv_facts = None
                inv_tors = None if inv_facts is None else _torsion_of(inv_facts)
                key = (add_name, circ_name, int(inv), int(ly), int(bi), tors, inv_tors, free)
                buckets[key] = buckets.get(key, 0) + 1
                pair = (add_name, circ_name)
                if pair not in witness:
                    witness[pair] = (perm, facts, inv_facts, int(inv), int(ly), int(bi))
    return axiom_hits, braid_hits, buckets, witness


def _fmt_tors(tors):
    if tors is None:
        return "NA"
    if not tors:
        return "-"
    return ",".join(str(d) for d in tors)


def world_braces(failures, lines):
    lines.append("W1B left skew braces, charge-defect Smith torsion, operations transported onto identity 0")
    for n, kinds_expect_axiom in ((6, 32), (8, None)):
        axiom, braid, buckets, witness = _census(n)
        lines.append("W1B-census n=%d axiom=%d braid=%d buckets=%d" % (n, axiom, braid, len(buckets)))
        if axiom != braid:
            failures.append("W1B n=%d axiom %d exceeds braid %d" % (n, axiom, braid))
        if n == 6 and (axiom != 32 or braid != 32):
            failures.append("W1B order6 hit count axiom=%d braid=%d" % (axiom, braid))
        if n == 8 and (axiom != 5016 or braid != 5016 or len(buckets) != 34):
            failures.append(
                "W1B order8 hit count axiom=%d braid=%d buckets=%d" % (axiom, braid, len(buckets))
            )
        for key in sorted(buckets, key=lambda k: (k[0], k[1], k[2], k[3], k[4], _fmt_tors(k[5]), _fmt_tors(k[6]), k[7])):
            add, circ, inv, ly, bi, tors, inv_tors, free = key
            lines.append(
                "W1B-bucket n=%d %s %s inv=%d ly=%d bi=%d tors=%s invtors=%s free=%d count=%d"
                % (n, add, circ, inv, ly, bi, _fmt_tors(tors), _fmt_tors(inv_tors), free, buckets[key])
            )
            if tors != inv_tors:
                failures.append("W1B inverse torsion asymmetry n=%d %s %s" % (n, add, circ))
            if n == 6:
                expect = {
                    ("S3", "Z6"): (0, 0, 1, (3,), 3, 12),
                    ("Z6", "S3"): (1, 0, 1, (), 4, 6),
                    ("S3", "S3"): (0, 0, 1, (), 3, 12),
                    ("Z6", "Z6"): (1, 1, 1, (), 6, 2),
                }
                got = (inv, ly, bi, tors, free, buckets[key])
                if (add, circ) not in expect or got != expect[(add, circ)]:
                    failures.append("W1B order6 bucket %s %s got %s" % (add, circ, got))
        if n == 6 and len(buckets) != 4:
            failures.append("W1B order6 bucket count %d" % len(buckets))
        if n == 8:
            _check_order8(buckets, failures)
        if n == 6:
            perm, facts, inv_facts, inv, ly, bi = witness[("S3", "Z6")]
            lines.append(
                "W1B-witness S3 Z6 perm=%s facts=%s invfacts=%s inv=%d ly=%d bi=%d"
                % (
                    ",".join(str(x) for x in perm),
                    ",".join(str(d) for d in facts),
                    ",".join(str(d) for d in inv_facts),
                    inv,
                    ly,
                    bi,
                )
            )
            if facts != (1, 1, 3) or inv != 0 or ly != 0:
                failures.append("W1B S3/Z6 witness drifted")
            perm2, facts2, inv_facts2, inv2, ly2, bi2 = witness[("Z6", "S3")]
            lines.append(
                "W1B-witness Z6 S3 perm=%s facts=%s invfacts=%s inv=%d ly=%d bi=%d"
                % (
                    ",".join(str(x) for x in perm2),
                    ",".join(str(d) for d in facts2),
                    ",".join(str(d) for d in inv_facts2),
                    inv2,
                    ly2,
                    bi2,
                )
            )
            if facts2 != (1, 1) or inv2 != 1 or ly2 != 0:
                failures.append("W1B Z6/S3 witness drifted")


def _check_order8(buckets, failures):
    """Necessity boundary: Z/4 torsion occurs both non-involutively and involutively."""
    saw_noninv_4 = 0
    saw_inv_4 = 0
    for key, count in buckets.items():
        add, circ, inv, ly, bi, tors, inv_tors, free = key
        if not bi or tors != inv_tors:
            failures.append("W1B order8 bad key %s" % (key,))
        both_nonab = add in ("D4", "Q8") and circ in ("D4", "Q8")
        if both_nonab:
            if inv != 0 or tors != () or ly != 0:
                failures.append("W1B both-nonabelian not torsion-free noninv %s" % (key,))
        if (add, circ) in (("D4", "Z8"), ("Q8", "Z8")):
            if (inv, ly, tors, free) != (0, 0, (4,), 4):
                failures.append("W1B cyclic-circle torsion %s" % (key,))
            saw_noninv_4 += count
        if (add, circ) in (("Z8", "D4"), ("Z8", "Q8")):
            if (inv, ly, tors) != (1, 0, (2,)):
                failures.append("W1B involutive swap %s" % (key,))
        if (add, circ) == ("Z8", "Z4xZ2"):
            if (inv, ly, tors, free) != (1, 0, (4,), 4):
                failures.append("W1B involutive Z/4 boundary %s" % (key,))
            saw_inv_4 += count
    if saw_noninv_4 != 16 + 48:
        failures.append("W1B noninv Z/4 count %d" % saw_noninv_4)
    if saw_inv_4 != 16:
        failures.append("W1B inv Z/4 count %d" % saw_inv_4)


def main():
    failures = []
    lines = []
    lines.append("qc_invariants_lab wave6d")
    _snf_self_check(failures)
    world1(failures, lines)
    world_braces(failures, lines)
    world2(failures, lines)
    world3(failures, lines)
    lines.append("FAILURES %d" % len(failures))
    for item in failures:
        lines.append("FAIL %s" % item)
    if not failures:
        lines.append("STATUS all-checks-passed")
    text = "\n".join(lines) + "\n"
    print(text, end="")


if __name__ == "__main__":
    main()
