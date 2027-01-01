#!/usr/bin/env python3
"""Independent falsifier for finite NOR+composition rigidity and rational Schur inertia.

Zero shared code with relalg_nor/, pillar_intersection/, and lean_relalg_schur/.
Stdlib only. No assert statements. Stdout is deterministic.
"""

from fractions import Fraction
import struct
import sys


def require(cond, msg):
    if not cond:
        sys.stdout.write("FAIL %s\n" % msg)
        sys.stdout.flush()
        raise SystemExit(1)


def mask_of(n):
    return (1 << (n * n)) - 1


def neg(rel, n):
    return (~rel) & mask_of(n)


def comp(a, b, n):
    rm = (1 << n) - 1
    brows = [(b >> (k * n)) & rm for k in range(n)]
    out = 0
    for i in range(n):
        ra = (a >> (i * n)) & rm
        row = 0
        k = 0
        while ra:
            if ra & 1:
                row |= brows[k]
            ra >>= 1
            k += 1
        out |= row << (i * n)
    return out


def transp(rel, n):
    out = 0
    for i in range(n):
        for j in range(n):
            if (rel >> (i * n + j)) & 1:
                out |= 1 << (j * n + i)
    return out


def ident(n):
    out = 0
    for i in range(n):
        out |= 1 << (i * n + i)
    return out


def edges_of(rel, n):
    out = []
    for i in range(n):
        for j in range(n):
            if (rel >> (i * n + j)) & 1:
                out.append("%d>%d" % (i, j))
    return ",".join(out) if out else "-"


def rows_cols(rel, n):
    rm = (1 << n) - 1
    rows = [(rel >> (i * n)) & rm for i in range(n)]
    cols = []
    for j in range(n):
        col = 0
        for i in range(n):
            if (rel >> (i * n + j)) & 1:
                col |= 1 << i
        cols.append(col)
    return rows, cols


def twin_relation(rel, n):
    rows, cols = rows_cols(rel, n)
    out = 0
    for i in range(n):
        for j in range(n):
            if rows[i] == rows[j] and cols[i] == cols[j]:
                out |= 1 << (i * n + j)
    return out


def sigma_term(rel, n):
    """Twin equivalence as a NOR+composition term in E and E^T.

    out-agree(x,y) = forall z, E(x,z) iff E(y,z)
                    = not (E ; not E^T)(x,y) and the swapped pair.
    in-agree(x,y)  = forall z, E(z,x) iff E(z,y)
                    = not (E^T ; not E)(x,y) and the swapped pair.
    """
    et = transp(rel, n)
    out_xy = neg(comp(rel, neg(et, n), n), n)
    out = out_xy & transp(out_xy, n)
    in_xy = neg(comp(et, neg(rel, n), n), n)
    inn = in_xy & transp(in_xy, n)
    return out & inn


def is_extensional(rel, n):
    _rows, cols = rows_cols(rel, n)
    return len(set(cols)) == n


def is_well_founded(rel, n):
    indeg = [0] * n
    succ = [[] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if (rel >> (i * n + j)) & 1:
                indeg[j] += 1
                succ[i].append(j)
    queue = [i for i in range(n) if indeg[i] == 0]
    head = 0
    seen = 0
    while head < len(queue):
        i = queue[head]
        head += 1
        seen += 1
        for j in succ[i]:
            indeg[j] -= 1
            if indeg[j] == 0:
                queue.append(j)
    return seen == n


def relation_transitive(rel, n):
    return (comp(rel, rel, n) & neg(rel, n)) == 0


def automorphism_count(rel, n):
    rm = (1 << n) - 1
    rows = [(rel >> (i * n)) & rm for i in range(n)]
    count = [0]
    used = [False] * n
    perm = [0] * n

    def bt(i):
        if i == n:
            count[0] += 1
            return
        loop_i = (rows[i] >> i) & 1
        for j in range(n):
            if used[j]:
                continue
            if ((rows[j] >> j) & 1) != loop_i:
                continue
            ok = True
            for p in range(i):
                if ((rows[p] >> i) & 1) != ((rows[perm[p]] >> j) & 1):
                    ok = False
                    break
                if ((rows[i] >> p) & 1) != ((rows[j] >> perm[p]) & 1):
                    ok = False
                    break
            if not ok:
                continue
            used[j] = True
            perm[i] = j
            bt(i + 1)
            used[j] = False

    bt(0)
    return count[0]


def strong_endomorphism_count(rel, n):
    rm = (1 << n) - 1
    rows = [(rel >> (i * n)) & rm for i in range(n)]
    count = 0
    images = [0] * n
    while True:
        ok = True
        for i in range(n):
            src = rows[i]
            dst = rows[images[i]]
            for j in range(n):
                if ((src >> j) & 1) != ((dst >> images[j]) & 1):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            count += 1
        pos = 0
        while pos < n:
            images[pos] += 1
            if images[pos] < n:
                break
            images[pos] = 0
            pos += 1
        else:
            break
    return count


def atoms_of(gens, n):
    full = mask_of(n)
    n2 = n * n
    color = [0] * n2
    for gi, gen in enumerate(gens):
        gg = gen & full
        bit = 1 << gi
        p = 0
        while p < n2:
            if gg & 1:
                color[p] |= bit
            gg >>= 1
            p += 1
    buckets = {}
    for p, col in enumerate(color):
        buckets[col] = buckets.get(col, 0) | (1 << p)
    blocks = list(buckets.values())
    guard = 0
    while True:
        guard += 1
        require(guard <= n2 + 3, "atom refinement did not stabilize")
        comps = []
        for a in blocks:
            for b in blocks:
                comps.append(comp(a, b, n))
        changed = False
        new_blocks = blocks
        for crel in comps:
            nxt = []
            split = False
            for block in new_blocks:
                inn = block & crel
                out = block & ~crel
                if inn and out:
                    split = True
                    nxt.append(inn)
                    nxt.append(out)
                else:
                    nxt.append(block)
            if split:
                changed = True
                new_blocks = nxt
        if not changed:
            return blocks
        blocks = new_blocks


def mixes_identity(blocks, n):
    for block in blocks:
        diag = False
        off = False
        bb = block
        p = 0
        while bb:
            if bb & 1:
                i, j = divmod(p, n)
                if i == j:
                    diag = True
                else:
                    off = True
                if diag and off:
                    return True
            bb >>= 1
            p += 1
    return False


def relation_in_algebra(rel, blocks):
    for block in blocks:
        inn = block & rel
        if inn != 0 and inn != block:
            return False
    return True


def pack(pairs, n):
    rel = 0
    for i, j in pairs:
        rel |= 1 << (i * n + j)
    return rel


def schroder_correct(rel_r, rel_s, n):
    eye = ident(n)
    left = (comp(rel_r, neg(rel_s, n), n) & eye) == 0
    right = (comp(rel_s, neg(rel_r, n), n) & eye) == 0
    return left and right


def schroder_brief(rel_r, rel_s, n):
    eye = ident(n)
    left = (comp(rel_r, neg(rel_s, n), n) & eye) == 0
    right = (comp(neg(rel_s, n), rel_r, n) & eye) == 0
    return left and right


def one_inclusion(rel_r, rel_s, n):
    """R^Tsubseteq S, i.e. R(x,y) implies S(y,x)."""
    n2 = n * n
    for p in range(n2):
        if (rel_r >> p) & 1:
            i, j = divmod(p, n)
            if ((rel_s >> (j * n + i)) & 1) == 0:
                return False
    return True


def units_of(blocks, n):
    m = len(blocks)
    require(m <= 12, "unit enumeration cap")
    found = []
    for mask in range(1 << m):
        uni = 0
        for i in range(m):
            if (mask >> i) & 1:
                uni |= blocks[i]
        ok = True
        for block in blocks:
            if comp(uni, block, n) != block or comp(block, uni, n) != block:
                ok = False
                break
        if ok:
            found.append(uni)
    return found


def frac_s(value):
    value = Fraction(value)
    if value.denominator == 1:
        return str(value.numerator)
    return "%d/%d" % (value.numerator, value.denominator)


def sym_swap(mat, i, j):
    if i == j:
        return
    mat[i], mat[j] = mat[j], mat[i]
    size = len(mat)
    for row in range(size):
        mat[row][i], mat[row][j] = mat[row][j], mat[row][i]


def inertia(matrix):
    """Exact Sylvester inertia of a symmetric rational matrix."""
    size = len(matrix)
    mat = [[Fraction(matrix[i][j]) for j in range(size)] for i in range(size)]
    pos = 0
    neg = 0
    zero = 0
    k = 0
    while k < size:
        piv = None
        for i in range(k, size):
            if mat[i][i] != 0:
                piv = i
                break
        if piv is not None:
            sym_swap(mat, k, piv)
            pivot = mat[k][k]
            if pivot > 0:
                pos += 1
            else:
                neg += 1
            pivot_row = [mat[k][j] for j in range(size)]
            for i in range(k + 1, size):
                factor = mat[i][k] / pivot
                if factor != 0:
                    for j in range(k, size):
                        mat[i][j] -= factor * pivot_row[j]
                mat[i][k] = Fraction(0)
            for i in range(k + 1, size):
                mat[k][i] = Fraction(0)
                for j in range(k + 1, size):
                    mat[j][i] = mat[i][j]
            k += 1
            continue
        pair = None
        for i in range(k, size):
            for j in range(i + 1, size):
                if mat[i][j] != 0:
                    pair = (i, j)
                    break
            if pair is not None:
                break
        if pair is None:
            zero += size - k
            break
        i, j = pair
        sym_swap(mat, k, i)
        sym_swap(mat, k + 1, j)
        off = mat[k][k + 1]
        require(off != 0 and mat[k][k] == 0 and mat[k + 1][k + 1] == 0, "2x2 pivot")
        pos += 1
        neg += 1
        inv_off = Fraction(1) / off
        for row in range(k + 2, size):
            vk = mat[row][k]
            vkk = mat[row][k + 1]
            ck = vkk * inv_off
            ckk = vk * inv_off
            for col in range(k, size):
                mat[row][col] -= ck * mat[k][col] + ckk * mat[k + 1][col]
            for col in range(k, size):
                mat[col][row] = mat[row][col]
            mat[row][k] = Fraction(0)
            mat[k][row] = Fraction(0)
            mat[row][k + 1] = Fraction(0)
            mat[k + 1][row] = Fraction(0)
        k += 2
    return pos, neg, zero


def is_pd(matrix):
    pos, neg, zero = inertia(matrix)
    return neg == 0 and zero == 0 and pos == len(matrix)


def det2(a, b, c):
    return a * c - b * b


def quad2(a, b, c, x, y):
    return a * x * x + 2 * b * x * y + c * y * y


def det3(a, b, c, d, e, f):
    return a * b * c + 2 * d * e * f - a * f * f - b * e * e - c * d * d


def quad3(a, b, c, d, e, f, x, y, z):
    return (
        a * x * x
        + b * y * y
        + c * z * z
        + 2 * d * x * y
        + 2 * e * x * z
        + 2 * f * y * z
    )


def sylvester2(f_coeffs, g_coeffs):
    """Sylvester matrix, highest-degree coefficient first."""
    deg_f = len(f_coeffs) - 1
    deg_g = len(g_coeffs) - 1
    size = deg_f + deg_g
    mat = [[Fraction(0) for _ in range(size)] for _ in range(size)]
    for i in range(deg_g):
        for j, coeff in enumerate(f_coeffs):
            mat[i][i + j] = Fraction(coeff)
    for i in range(deg_f):
        for j, coeff in enumerate(g_coeffs):
            mat[deg_g + i][i + j] = Fraction(coeff)
    return mat


def bareiss_det(matrix):
    size = len(matrix)
    mat = [[Fraction(matrix[i][j]) for j in range(size)] for i in range(size)]
    sign = 1
    prev = Fraction(1)
    for k in range(size - 1):
        if mat[k][k] == 0:
            swap = None
            for i in range(k + 1, size):
                if mat[i][k] != 0:
                    swap = i
                    break
            if swap is None:
                return Fraction(0)
            mat[k], mat[swap] = mat[swap], mat[k]
            sign = -sign
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                mat[i][j] = (mat[k][k] * mat[i][j] - mat[i][k] * mat[k][j]) / prev
            mat[i][k] = Fraction(0)
        prev = mat[k][k]
    return sign * mat[size - 1][size - 1]


def poly_gcd_degree(f_coeffs, g_coeffs):
    """Degree of the monic gcd. Coefficients are highest-degree first.

    One subtraction of lead * x^{deg a - deg b} * b cancels a's leading term.
    In highest-first order that multiple lines up at index 0, so the shorter
    coefficient list is subtracted from the front.
    """

    def trim(poly):
        while poly and poly[0] == 0:
            poly = poly[1:]
        return poly

    a = trim([Fraction(c) for c in f_coeffs])
    b = trim([Fraction(c) for c in g_coeffs])
    steps = 0
    while a and b:
        steps += 1
        require(steps <= len(f_coeffs) + len(g_coeffs) + 2, "polynomial gcd did not drop degree")
        if len(a) < len(b):
            a, b = b, a
        lead = a[0] / b[0]
        nxt = a[:]
        for i, coeff in enumerate(b):
            nxt[i] -= lead * coeff
        a = b
        b = trim(nxt)
    result = a or b
    if not result:
        return 0
    return len(result) - 1


def rank_rational(matrix):
    mat = [[Fraction(matrix[i][j]) for j in range(len(matrix[0]))] for i in range(len(matrix))]
    rows = len(mat)
    cols = len(mat[0]) if rows else 0
    rank = 0
    pivot_col = 0
    for row in range(rows):
        if pivot_col >= cols:
            break
        sel = None
        for i in range(row, rows):
            if mat[i][pivot_col] != 0:
                sel = i
                break
        if sel is None:
            pivot_col += 1
            continue
        mat[row], mat[sel] = mat[sel], mat[row]
        pivot = mat[row][pivot_col]
        for i in range(rows):
            if i == row:
                continue
            if mat[i][pivot_col] != 0:
                factor = mat[i][pivot_col] / pivot
                for j in range(pivot_col, cols):
                    mat[i][j] -= factor * mat[row][j]
        rank += 1
        pivot_col += 1
    return rank


def lambdas(weight):
    base = (Fraction(3) + 2 * weight) / 4
    return -Fraction(1, 2) + base, -Fraction(1, 2) + base, -Fraction(3, 2) + base


def boussinesq_symbol(q, weight, beta, nu=Fraction(1), kappa=Fraction(1)):
    lu, _lb, lt = lambdas(weight)
    couple = Fraction(beta) / 2
    return [[nu * q + lu, couple], [couple, kappa * q + lt]]


def mhd_symbol(q, weight, beta, gamma, eps, nu=Fraction(1), eta=Fraction(1), kappa=Fraction(1)):
    lu, lb, lt = lambdas(weight)
    couple_b = Fraction(eps) * Fraction(gamma)
    couple_t = Fraction(beta) / 2
    return [
        [nu * q + lu, couple_b, couple_t],
        [couple_b, eta * q + lb, Fraction(0)],
        [couple_t, Fraction(0), kappa * q + lt],
    ]


def sym_part(matrix):
    size = len(matrix)
    return [
        [(matrix[i][j] + matrix[j][i]) / 2 for j in range(size)]
        for i in range(size)
    ]


def main():
    lines = []

    def emit(text):
        lines.append(text)

    emit("AC_GUILLOTINE_INDEPENDENT")

    # --- Schroder / converse characterization ---
    brief_bad = None
    correct_bad = {1: 0, 2: 0, 3: 0}
    inclusion_bad = {1: 0, 2: 0}
    for n in (1, 2, 3):
        total = 1 << (n * n)
        eye_n = ident(n)
        for rel_r in range(total):
            conv_r = transp(rel_r, n)
            upper = total if n <= 2 else total
            for rel_s in range(upper):
                got = schroder_correct(rel_r, rel_s, n)
                if got != (rel_s == conv_r):
                    correct_bad[n] += 1
                if n <= 2:
                    brief = schroder_brief(rel_r, rel_s, n)
                    incl = one_inclusion(rel_r, rel_s, n)
                    if brief != incl:
                        inclusion_bad[n] += 1
                    if brief and rel_s != conv_r and brief_bad is None:
                        brief_bad = (n, rel_r, rel_s)
    require(brief_bad is not None, "brief converse pair was not falsified")
    require(correct_bad[1] == 0 and correct_bad[2] == 0 and correct_bad[3] == 0, "corrected Schroder failed")
    require(inclusion_bad[1] == 0 and inclusion_bad[2] == 0, "brief pair is not exactly one inclusion")
    bn, br, bs = brief_bad
    emit(
        "schroder_brief_counterexample n=%d R=%d S=%d edgesR=%s edgesS=%s"
        % (bn, br, bs, edges_of(br, bn), edges_of(bs, bn))
    )
    emit(
        "schroder_correct_mismatches n1=%d n2=%d n3=%d"
        % (correct_bad[1], correct_bad[2], correct_bad[3])
    )
    emit(
        "brief_pair_equals_RT_subseteq_S mismatches_n1=%d mismatches_n2=%d"
        % (inclusion_bad[1], inclusion_bad[2])
    )

    # --- Finite digraph census ---
    sigma_bad = 0
    closure_bad = 0
    unit_bad = 0
    ext_wf_aut_bad = 0
    ext_endo_bad = 0
    ext_wf_endo_bad = 0
    i_from_e_but_not_et = 0
    minimal = {
        "full_twins": None,
        "asymmetric_full_twins": None,
        "symmetric_full_twins_with_edge": None,
        "out_twin_not_full": None,
        "in_twin_not_full": None,
        "rigid_not_wf": None,
        "rigid_wf_not_extensional": None,
        "nonrigid_extensional": None,
        "wf_nonextensional_nonrigid": None,
        "twinfree_I_not_from_E_alone": None,
        "subalgebra_unit_not_I": None,
    }

    def better(record, n, rel):
        key = (n, rel.bit_count(), rel)
        return record is None or key < record[0]

    def remember(name, n, rel, payload):
        if better(minimal[name], n, rel):
            minimal[name] = ((n, rel.bit_count(), rel), payload)

    for n in (1, 2, 3, 4):
        total = 1 << (n * n)
        eye_n = ident(n)
        for rel in range(total):
            sigma = sigma_term(rel, n)
            twins = twin_relation(rel, n)
            if sigma != twins:
                sigma_bad += 1
            ext = is_extensional(rel, n)
            wf = is_well_founded(rel, n)
            aut = automorphism_count(rel, n)
            has_twin = twins != eye_n
            rows, cols = rows_cols(rel, n)
            out_twin = len(set(rows)) < n
            in_twin = len(set(cols)) < n
            if ext and wf and aut != 1:
                ext_wf_aut_bad += 1
            if n <= 3:
                blocks = atoms_of((rel, transp(rel, n)), n)
                mixes = mixes_identity(blocks, n)
                if mixes != has_twin:
                    closure_bad += 1
                if not relation_in_algebra(sigma, blocks):
                    closure_bad += 1
                units = units_of(blocks, n)
                if units != [sigma]:
                    unit_bad += 1
                et = transp(rel, n)
                blocks_e = atoms_of((rel,), n)
                i_in_e = not mixes_identity(blocks_e, n)
                et_in_e = relation_in_algebra(et, blocks_e)
                if (not has_twin) and (not i_in_e):
                    remember(
                        "twinfree_I_not_from_E_alone",
                        n,
                        rel,
                        "et_in_E=%d" % (1 if et_in_e else 0),
                    )
                if i_in_e and not et_in_e:
                    i_from_e_but_not_et += 1
                if n <= 3:
                    endos = strong_endomorphism_count(rel, n)
                    if ext and endos != aut:
                        ext_endo_bad += 1
                    if ext and wf and endos != 1:
                        ext_wf_endo_bad += 1
            if has_twin:
                remember("full_twins", n, rel, "aut=%d ext=%d wf=%d" % (aut, int(ext), int(wf)))
                if rel != transp(rel, n):
                    remember("asymmetric_full_twins", n, rel, "aut=%d" % aut)
                if rel == transp(rel, n) and rel != 0:
                    remember("symmetric_full_twins_with_edge", n, rel, "aut=%d" % aut)
            if out_twin and not has_twin:
                remember("out_twin_not_full", n, rel, "ext=%d wf=%d" % (int(ext), int(wf)))
            if in_twin and not has_twin:
                remember("in_twin_not_full", n, rel, "ext=%d wf=%d" % (int(ext), int(wf)))
            if aut == 1 and not wf:
                remember("rigid_not_wf", n, rel, "ext=%d twin=%d" % (int(ext), int(has_twin)))
            if aut == 1 and wf and not ext:
                remember("rigid_wf_not_extensional", n, rel, "twin=%d" % int(has_twin))
            if aut > 1 and ext:
                remember("nonrigid_extensional", n, rel, "wf=%d aut=%d" % (int(wf), aut))
            if wf and (not ext) and aut > 1:
                remember("wf_nonextensional_nonrigid", n, rel, "aut=%d" % aut)
            if has_twin and n <= 3:
                remember(
                    "subalgebra_unit_not_I",
                    n,
                    rel,
                    "unit=%s" % edges_of(sigma, n),
                )

    require(sigma_bad == 0, "sigma term missed a twin")
    require(closure_bad == 0, "closure disagreed with twin obstruction")
    require(unit_bad == 0, "subalgebra unit was not exactly sigma")
    require(ext_wf_aut_bad == 0, "extensional well-founded digraph had a nontrivial aut")
    require(ext_endo_bad == 0, "extensional strong endomorphisms were not exactly Aut")
    require(ext_wf_endo_bad == 0, "extensional well-founded digraph had a nontrivial strong endo")
    emit("sigma_equals_twin_relation mismatches_n<=4=%d" % sigma_bad)
    emit("closure_iff_twinfree mismatches_n<=3=%d" % closure_bad)
    emit("subalgebra_unit_equals_sigma mismatches_n<=3=%d" % unit_bad)
    emit("extensional_wf_nontrivial_aut count_n<=4=%d" % ext_wf_aut_bad)
    emit("extensional_strong_endo_equals_aut mismatches_n<=3=%d" % ext_endo_bad)
    emit("I_from_E_alone_without_ET count_n<=3=%d" % i_from_e_but_not_et)

    # n=4: Id in <E> while E^T is outside <E>. Closure is one generator.
    i_without_et = None
    i_without_et_count = 0
    for rel in range(1 << 16):
        blocks_e = atoms_of((rel,), 4)
        if mixes_identity(blocks_e, 4):
            continue
        if relation_in_algebra(transp(rel, 4), blocks_e):
            continue
        i_without_et_count += 1
        if i_without_et is None or (rel.bit_count(), rel) < (
            i_without_et.bit_count(),
            i_without_et,
        ):
            i_without_et = rel
    if i_without_et is None:
        emit("I_in_E_without_ET n=4 count=0")
    else:
        emit(
            "I_in_E_without_ET n=4 count=%d minimal_edges=%d rel=%d pairs=%s"
            % (
                i_without_et_count,
                i_without_et.bit_count(),
                i_without_et,
                edges_of(i_without_et, 4),
            )
        )

    for name in (
        "full_twins",
        "asymmetric_full_twins",
        "symmetric_full_twins_with_edge",
        "out_twin_not_full",
        "in_twin_not_full",
        "rigid_not_wf",
        "rigid_wf_not_extensional",
        "nonrigid_extensional",
        "wf_nonextensional_nonrigid",
        "twinfree_I_not_from_E_alone",
        "subalgebra_unit_not_I",
    ):
        rec = minimal[name]
        require(rec is not None, "missing minimal " + name)
        (n, nedges, rel), payload = rec
        emit(
            "minimal_%s n=%d edges=%d rel=%d pairs=%s %s"
            % (name, n, nedges, rel, edges_of(rel, n), payload)
        )

    # Named adversarial families. Theorem survival is a positive record.
    families = (
        ("self_loop", 1, ((0, 0),)),
        ("empty_n2", 2, ()),
        ("complete_n2", 2, ((0, 0), (0, 1), (1, 0), (1, 1))),
        ("two_cycle", 2, ((0, 1), (1, 0))),
        ("single_arc", 2, ((0, 1),)),
        ("both_loops", 2, ((0, 0), (1, 1))),
        ("out_twins_into_0", 2, ((0, 0), (1, 0))),
        ("in_twins_from_0", 2, ((0, 0), (0, 1))),
        ("asymmetric_twins", 3, ((0, 2), (1, 2))),
        ("asymmetric_twins_loop", 3, ((0, 2), (1, 2), (2, 2))),
        ("undirected_path", 3, ((0, 1), (1, 0), (1, 2), (2, 1))),
        ("chain_not_transitive", 3, ((0, 1), (1, 2))),
        ("three_cycle", 3, ((0, 1), (1, 2), (2, 0))),
        ("three_cycle_loops", 3, ((0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (2, 0))),
        ("isolated_plus_arc", 3, ((0, 2),)),
        ("V2_membership", 2, ((0, 1),)),
        ("V3_ackermann", 4, ((0, 1), (0, 3), (1, 2), (1, 3))),
    )
    for name, n, pairs in families:
        rel = pack(pairs, n)
        eye_n = ident(n)
        sigma = sigma_term(rel, n)
        blocks = atoms_of((rel, transp(rel, n)), n)
        blocks_e = atoms_of((rel,), n)
        i_et = not mixes_identity(blocks, n)
        i_e = not mixes_identity(blocks_e, n)
        et_in = relation_in_algebra(transp(rel, n), blocks_e)
        emit(
            "family %s n=%d pairs=%s twin=%d ext=%d wf=%d reltrans=%d aut=%d I_ET=%d I_E=%d ET_in_E=%d sigma_is_I=%d natoms=%d"
            % (
                name,
                n,
                edges_of(rel, n),
                int(sigma != eye_n),
                int(is_extensional(rel, n)),
                int(is_well_founded(rel, n)),
                int(relation_transitive(rel, n)),
                automorphism_count(rel, n),
                int(i_et),
                int(i_e),
                int(et_in),
                int(sigma == eye_n),
                len(blocks),
            )
        )

    for n in (4, 5, 6, 7, 8):
        pairs = tuple((i, (i + 1) % n) for i in range(n))
        rel = pack(pairs, n)
        sigma = sigma_term(rel, n)
        require(sigma == ident(n), "directed cycle lost the identity")
        require(transp(rel, n) == pack(tuple((i, (i - 1) % n) for i in range(n)), n), "cycle transpose")
        emit("family directed_cycle n=%d sigma_is_I=1 aut=%d wf=0 ext=1" % (n, automorphism_count(rel, n)))

    # Ackermann V_k membership, k=1..4. V_4 has 16 vertices: sigma only.
    for k in (1, 2, 3, 4):
        n = 1 << k
        rel = 0
        for j in range(n):
            bits = j
            i = 0
            while bits:
                if bits & 1:
                    rel |= 1 << (i * n + j)
                bits >>= 1
                i += 1
        sigma = sigma_term(rel, n)
        require(sigma == ident(n), "Ackermann rank lost the identity")
        require(is_extensional(rel, n), "Ackermann rank not extensional")
        require(is_well_founded(rel, n), "Ackermann rank not well-founded")
        emit("family ackermann_V%d n=%d sigma_is_I=1 ext=1 wf=1 reltrans=%d" % (k, n, int(relation_transitive(rel, n))))

    # --- Schur / inertia, independent of any miner certificate ---
    require(inertia([[1, 0], [0, 1]]) == (2, 0, 0), "I2 inertia")
    require(inertia([[0, 1], [1, 0]]) == (1, 1, 0), "hyperbolic inertia")
    require(inertia([[1, 0], [0, 0]]) == (1, 0, 1), "rank1 inertia")
    require(inertia([[0, 0], [0, 0]]) == (0, 0, 2), "zero inertia")
    require(inertia([[1, 1], [1, 1]]) == (1, 0, 1), "repeated row inertia")
    grid_bad = 0
    for a in range(-6, 7):
        for b in range(-6, 7):
            for c in range(-6, 7):
                mat = [[a, b], [b, c]]
                pd = is_pd(mat)
                crit = a > 0 and det2(a, b, c) > 0
                if pd != crit:
                    grid_bad += 1
                if crit:
                    for x in range(-3, 4):
                        for y in range(-3, 4):
                            if x == 0 and y == 0:
                                continue
                            if quad2(a, b, c, x, y) <= 0:
                                grid_bad += 1
    require(grid_bad == 0, "2x2 Sylvester grid failed")
    grid3_bad = 0
    for a in range(-2, 3):
        for b in range(-2, 3):
            for c in range(-2, 3):
                for d in range(-2, 3):
                    for e in range(-2, 3):
                        for f in range(-1, 2):
                            mat = [[a, d, e], [d, b, f], [e, f, c]]
                            pd = is_pd(mat)
                            pivot = a * b - d * d
                            crit = a > 0 and pivot > 0 and det3(a, b, c, d, e, f) > 0
                            if pd != crit:
                                grid3_bad += 1
    require(grid3_bad == 0, "3x3 Sylvester grid failed")
    emit("schur2_iff_grid mismatches=%d" % grid_bad)
    emit("schur3_iff_grid mismatches=%d" % grid3_bad)

    bound = 94906265
    require(bound * bound <= (1 << 53), "exact-float bound")
    require((bound + 1) * (bound + 1) > (1 << 53), "next square leaves the mantissa")
    # Every integer with absolute value <= 2^53 is a float64 value, so no
    # 2x2 integer det drifts at or below this entry bound.
    emit("float_det_exact_for_max_abs<=%d" % bound)
    a_drift, b_drift, c_drift = bound + 1, 1, bound + 1
    exact_value = a_drift * c_drift - b_drift * b_drift
    float_value = float(a_drift) * float(c_drift) - float(b_drift) * float(b_drift)
    require(exact_value == (bound + 1) * (bound + 1) - 1, "value drift setup")
    require(float_value == float((bound + 1) * (bound + 1)), "value drift float")
    require(float_value != exact_value, "value drift missing")
    emit(
        "float_value_drift A=%d B=%d C=%d exact_det=%d float_det_hex=%s"
        % (a_drift, b_drift, c_drift, exact_value, float_value.hex())
    )
    a_col, b_col, c_col = bound, bound + 1, bound + 2
    exact_col = a_col * c_col - b_col * b_col
    float_col = float(a_col) * float(c_col) - float(b_col) * float(b_col)
    require(exact_col == -1 and float_col == 0.0, "inertia collapse witness")
    pos, neg, zero = inertia([[a_col, b_col], [b_col, c_col]])
    require((pos, neg, zero) == (1, 1, 0), "collapse matrix not indefinite")
    emit(
        "float_inertia_collapse A=%d B=%d C=%d exact_det=%d float_det=0 exact_inertia=1,1,0 float_inertia_reads_semidefinite=1"
        % (a_col, b_col, c_col, exact_col)
    )
    b_fn = 1 << 27
    c_fn = b_fn * b_fn + 1
    exact_fn = 1 * c_fn - b_fn * b_fn
    float_fn = float(1) * float(c_fn) - float(b_fn) * float(b_fn)
    require(exact_fn == 1 and float_fn == 0.0, "false-negative PD witness")
    require(is_pd([[1, b_fn], [b_fn, c_fn]]), "false-negative matrix is not PD")
    emit(
        "float_false_negative_pd A=1 B=%d C=%d exact_det=1 float_det=0"
        % (b_fn, c_fn)
    )
    b_ok = 1 << 26
    c_ok = b_ok * b_ok + 1
    float_ok = float(1) * float(c_ok) - float(b_ok) * float(b_ok)
    require(float_ok == 1.0, "smaller power still exact")
    emit("float_pd_still_exact_at B=2^26 det=1")

    # Boundary and near-singular MHD / Boussinesq symbols. Exact inertia only.
    cases = (
        ("endpoint_q0_beta0", 0, Fraction(-1, 2), 0, None, None),
        ("endpoint_q0_beta1", 0, Fraction(-1, 2), 1, None, None),
        ("endpoint_q1_beta0", 1, Fraction(-1, 2), 0, None, None),
        ("endpoint_q2_beta0", 2, Fraction(-1, 2), 0, None, None),
        # At q=2 and w=-1/2 the symbol is [[2, beta/2], [beta/2, 1]].
        # It is positive definite exactly when beta^2 < 8.
        ("coercive_beta_14_5", 2, Fraction(-1, 2), Fraction(14, 5), None, None),
        ("indefinite_beta_3", 2, Fraction(-1, 2), 3, None, None),
    )
    for name, q, weight, beta, _g, _e in cases:
        mat = boussinesq_symbol(q, weight, beta)
        pos, neg, zero = inertia(mat)
        det = mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
        emit(
            "boussinesq %s q=%s w=%s beta=%s det=%s inertia=%d,%d,%d pd=%d"
            % (
                name,
                frac_s(q),
                frac_s(weight),
                frac_s(beta),
                frac_s(det),
                pos,
                neg,
                zero,
                int(pos == 2 and neg == 0 and zero == 0),
            )
        )
    require(is_pd(boussinesq_symbol(2, Fraction(-1, 2), Fraction(14, 5))), "beta 14/5 left the coercive side")
    require(
        inertia(boussinesq_symbol(2, Fraction(-1, 2), 3)) == (1, 1, 0),
        "beta 3 did not cross the beta^2=8 wall",
    )
    # Epsilon sign and skew-versus-symmetric coupling.
    for eps in (1, -1):
        mat = mhd_symbol(2, Fraction(-1, 2), 1, Fraction(3, 2), eps, eta=Fraction(1, 2))
        emit(
            "mhd_symmetric_eps %+d inertia=%s"
            % (eps, "%d,%d,%d" % inertia(mat))
        )
    require(
        inertia(mhd_symbol(2, Fraction(-1, 2), 1, Fraction(3, 2), 1, eta=Fraction(1, 2)))
        == inertia(mhd_symbol(2, Fraction(-1, 2), 1, Fraction(3, 2), -1, eta=Fraction(1, 2))),
        "epsilon sign changed symmetric inertia",
    )
    skew = [
        [Fraction(2), Fraction(10**9)],
        [Fraction(-(10**9)), Fraction(3)],
    ]
    require(inertia(sym_part(skew)) == (2, 0, 0), "skew coupling leaked into the energy")
    emit("skew_coupling_energy_inertia=2,0,0 g=10^9")
    # Ideal MHD, eta=0, q=0, critical weight: magnetic pivot is zero.
    ideal = mhd_symbol(0, Fraction(-1, 2), 0, 0, 1, eta=Fraction(0))
    emit("ideal_mhd_endpoint inertia=%s" % ("%d,%d,%d" % inertia(ideal)))
    require(inertia(ideal)[2] > 0, "ideal endpoint was called definite")

    # Glide representation: translation Jacobian has det +1; Fourier mode m
    # is multiplied by exp(i*pi) = -1. The character is not the Jacobian det.
    jac = ((Fraction(1), Fraction(0), Fraction(0)), (Fraction(0), Fraction(1), Fraction(0)), (Fraction(0), Fraction(0), Fraction(1)))
    jac_det = (
        jac[0][0] * (jac[1][1] * jac[2][2] - jac[1][2] * jac[2][1])
        - jac[0][1] * (jac[1][0] * jac[2][2] - jac[1][2] * jac[2][0])
        + jac[0][2] * (jac[1][0] * jac[2][1] - jac[1][1] * jac[2][0])
    )
    require(jac_det == 1, "translation Jacobian")
    character = -1
    plane = ((Fraction(-1), Fraction(0)), (Fraction(0), Fraction(-1)))
    plane_det = plane[0][0] * plane[1][1] - plane[0][1] * plane[1][0]
    require(plane_det == 1 and character == -1 and character != jac_det, "glide character")
    emit("glide_translation_det=1 mode_m_character=-1 plane_det=1 character_equals_det=0")

    # Sylvester / Schur intersection: resultant of coprime linears is ±1,
    # and the same 2x2 is a Schur determinant. Float loses it at 2^53.
    modulus = 1 << 53
    syl = sylvester2([1, -modulus], [1, -(modulus + 1)])
    exact_res = bareiss_det(syl)
    float_res = float(syl[0][0]) * float(syl[1][1]) - float(syl[0][1]) * float(syl[1][0])
    require(exact_res == -1 and float_res == 0.0, "Sylvester float drift")
    require(poly_gcd_degree([1, -modulus], [1, -(modulus + 1)]) == 0, "coprime linears")
    require(rank_rational(syl) == 2, "full rank Sylvester")
    common = sylvester2([1, -3], [1, -3])
    require(bareiss_det(common) == 0 and poly_gcd_degree([1, -3], [1, -3]) == 1, "common root")
    require(rank_rational(common) == 1, "rank drop")
    # Schur rank additivity on an invertible leading entry.
    block = [
        [Fraction(2), Fraction(4), Fraction(0)],
        [Fraction(4), Fraction(9), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(3)],
    ]
    schur = block[1][1] - block[1][0] * block[0][0] ** -1 * block[0][1]
    # 2x2 Schur of the trailing block after eliminating the (0,0) pivot, full rank check.
    require(is_pd([[Fraction(x) for x in row] for row in [[2, 4, 0], [4, 9, 1], [0, 1, 3]]]), "sample pd")
    emit(
        "sylvester_float_drift M=2^53 exact_resultant=-1 float_resultant=0 gcd_degree=0"
    )
    emit("sylvester_common_root det=0 rank=1 gcd_degree=1")
    emit("schur_sample_pivot=%s" % frac_s(schur))

    # Independent recomputation of the pillar certificate. No import of that module.
    def igcd(aa, bb):
        aa, bb = abs(int(aa)), abs(int(bb))
        while bb:
            aa, bb = bb, aa % bb
        return aa

    pair = [[Fraction(1, 2), Fraction(-4, 5)], [Fraction(4, 5), Fraction(1, 2)]]
    trace = pair[0][0] + pair[1][1]
    cdet = pair[0][0] * pair[1][1] - pair[0][1] * pair[1][0]
    cdisc = trace * trace - 4 * cdet
    require(trace == 1 and cdet == Fraction(89, 100) and cdisc == Fraction(-64, 25), "complex block certificate")
    deflated_det = pair[0][0] * pair[1][1]
    require(deflated_det == Fraction(1, 4) and deflated_det != cdet, "premature deflation")
    printed_expect = Fraction(943398113, 1000000000)
    printed_gap = printed_expect * printed_expect - Fraction(89, 100)
    require(printed_gap == Fraction(-388039231, 10**18), "printed rho square gap")
    printed_bad = Fraction(116157731, 100000000)
    bad_gap = printed_bad * printed_bad - Fraction(89, 100)
    require(bad_gap != 0 and abs(bad_gap) > Fraction(2, 5), "historical rho is not this modulus")
    emit(
        "complex_block det=%s disc=%s deflated_det=%s printed_gap=%s bad_gap_abs_gt_2/5=1"
        % (frac_s(cdet), frac_s(cdisc), frac_s(deflated_det), frac_s(printed_gap))
    )
    # Fraction replay of this certificate does not use float. The same arithmetic
    # in float64 already misses the correctly rounded 89/100, because 4/5 is not dyadic.
    float_pair_det = float(pair[0][0]) * float(pair[1][1]) - float(pair[0][1]) * float(pair[1][0])
    rounded_exact = float(Fraction(89, 100))
    ulp_gap = abs(int.from_bytes(struct.pack(">d", float_pair_det), "big") - int.from_bytes(struct.pack(">d", rounded_exact), "big"))
    require(float_pair_det != rounded_exact and ulp_gap == 1, "complex-block float drift was not 1 ulp")
    emit(
        "complex_block_fraction_drift=0 float64_det_hex=%s rounded_exact_hex=%s ulp_gap=%d"
        % (float_pair_det.hex(), rounded_exact.hex(), ulp_gap)
    )

    wall = [[Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(1, 2)]]
    past = [[Fraction(1, 2), Fraction(1)], [Fraction(1), Fraction(1, 2)]]
    require(inertia(wall) == (1, 0, 1) and bareiss_det(wall) == 0, "magnetic wall")
    require(inertia(past) == (1, 1, 0) and bareiss_det(past) == Fraction(-3, 4), "past magnetic wall")
    emit("mhd_wall_sigma_1/2 inertia=1,0,1 det=0")
    emit("mhd_past_sigma_1 inertia=1,1,0 det=-3/4")

    snf_bad = 0
    families = (
        (4, 1, 4),
        (2, 3, 2),
        (4, 6, 9),
        (5, 0, 7),
        (0, 1, 0),
        (8, 12, 18),
        (3, 5, 7),
        (0, 0, 0),
        (6, 0, 9),
        (9, 6, 3),
        (9, -6, -3),
    )
    for aa, bb, cc in families:
        g_h = igcd(igcd(aa, bb), cc)
        det_h = aa * cc - bb * bb
        g_s = igcd(igcd(aa, bb), cc)
        det_s = aa * (-cc) - (-bb) * bb
        if g_h != g_s or abs(det_h) != abs(det_s) or det_s != -det_h:
            snf_bad += 1
        if g_h == 0:
            factors = (0, 0)
        else:
            factors = (g_h, abs(det_h) // g_h)
            if factors[1] % factors[0] != 0:
                snf_bad += 1
        twisted_det = aa * cc - (-bb) * (-bb)
        if twisted_det != det_h:
            snf_bad += 1
        h_mat = [[aa, bb], [bb, cc]]
        t_mat = [[aa, -bb], [-bb, cc]]
        if inertia(h_mat) != inertia(t_mat):
            snf_bad += 1
        _ = factors
    require(snf_bad == 0, "hessian/sylvester Smith identity")
    emit("snf_hessian_equals_onesided_sylvester mismatches=%d" % snf_bad)

    hermite_bad = 0
    for xi, eta in ((0, 1), (2, 5), (-3, 4), (2, 8), (1, 1), (7, 7), (-2, -5)):
        def hermite(xx, yy):
            xx, yy = Fraction(xx), Fraction(yy)

            def value(zz):
                return [zz**i for i in range(4)]

            def deriv(zz):
                return [Fraction(0), Fraction(1), 2 * zz, 3 * zz * zz]

            return [value(xx), deriv(xx), value(yy), deriv(yy)]

        got = bareiss_det(hermite(xi, eta))
        if got != (Fraction(xi) - Fraction(eta)) ** 4:
            hermite_bad += 1
    require(hermite_bad == 0, "hermite determinant")
    emit("hermite_det_mismatches=%d" % hermite_bad)

    arrow_bad = 0
    for alpha, pp, qq, beta, gamma in (
        (2, 3, 4, 5, 6),
        (1, 1, 0, 1, 1),
        (4, 2, 2, 1, 3),
        (3, 0, 0, 5, 7),
        (2, 2, 2, 2, 2),
    ):
        hess = [
            [Fraction(alpha), Fraction(pp), Fraction(qq)],
            [Fraction(pp), Fraction(beta), Fraction(0)],
            [Fraction(qq), Fraction(0), Fraction(gamma)],
        ]
        phi = Fraction(alpha) * Fraction(beta) - Fraction(pp) ** 2
        psi = Fraction(alpha) * Fraction(gamma) - Fraction(qq) ** 2
        cross = Fraction(pp) * Fraction(qq)
        sylv = [[phi, -cross], [cross, -psi]]
        if bareiss_det(sylv) != -Fraction(alpha) * bareiss_det(hess):
            arrow_bad += 1
    require(arrow_bad == 0, "arrowhead resultant")
    emit("arrowhead_resultant_mismatches=%d" % arrow_bad)

    rank2_hits = 0
    rank2_checked = 0
    for a_diag in (Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(5, 2)):
        for b_diag in (Fraction(1, 2), Fraction(1), Fraction(2)):
            for c_diag in (Fraction(3, 2), Fraction(2), Fraction(5, 2)):
                for p_coef in (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2)):
                    for q_coef in (Fraction(0), Fraction(1, 2), Fraction(1)):
                        rank2_checked += 1
                        # Schur of the two slave rows after eliminating a positive pivot.
                        s00 = b_diag - p_coef * p_coef / a_diag
                        s01 = -p_coef * q_coef / a_diag
                        s11 = c_diag - q_coef * q_coef / a_diag
                        if s00 == 0 and s01 == 0 and s11 == 0:
                            rank2_hits += 1
    require(rank2_hits == 0 and rank2_checked == 4 * 3 * 3 * 4 * 3, "positive diagonals allowed a zero Schur block")
    killed = [[Fraction(1), Fraction(1), Fraction(0)], [Fraction(1), Fraction(1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(0)]]
    require(inertia(killed) == (1, 0, 2), "killed diagonal did not open corank 2")
    emit("positive_diagonal_zero_schur_hits=0/%d killed_diagonal_inertia=1,0,2" % rank2_checked)

    # Historical complex-block rho is not reproduced here: this script does not
    # call the floating QR. The rational certificate is the attack on that path.
    emit("qr_historical_rho_not_used=1")
    emit("status=pass")
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
