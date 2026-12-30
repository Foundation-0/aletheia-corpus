#!/usr/bin/env python3
"""Mathematical audit of the F4 Hermitian cut theory (zero floats, explicit requires).

Verifies:
  A. F4 arithmetic: x*conj(x)=1 on F4^*, H(c)=wt(c) mod 2 (exhaustive n<=3).
  B. Coset parity splits for orthonormal m-dim U, m=1..4, exhaustive over all
     (h0, a) models: splits (1,3), (6,10), (28,36), (120,136).
  C. Zero-coset orientation theorem: for EVERY Hermitian-nondegenerate subspace
     U of F4^n (exhaustive, n<=4) and random larger: #even-#odd = (-2)^m.
  D. Extension-license lemma on an exhaustive universe of small codes
     (systematic [I_k|A], n<=5, k<=3, plus n=6,k<=2 and random n=6,k=3):
       - non-extendability equivalence (direct g-enumeration),
       - m=2/3/4 lemma: licenses => orthonormal m-tuple of weight-d words,
       - cut soundness: rank(C)>=m => N_even<=B0(m), N_odd<=B1(m) (NO false exclusion),
       - m=1 case split soundness (odd word => 1D bounds; all-even => 2k<=n).
  E. Known codes: hexacode [6,3,4]_4 (explicit, Hermitian self-dual), [5,2,4]_4,
     random codes: cut bounds never violated.
Output: deterministic JSON on stdout.
"""
import itertools, json, os, sys, random

HERE = os.path.dirname(os.path.abspath(__file__))


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"AUDIT_FAILURE: {msg}")


# ---------------------------------------------------------------- F4
def f4_add(x, y):
    return x ^ y


def f4_mul(x, y):
    res = 0
    for bit in (0, 1):
        if (y >> bit) & 1:
            res ^= (x << bit)
    if res & 4:
        res ^= 0b111
    return res


def f4_conj(x):
    return f4_mul(x, x)


def f4_trace(x):
    return f4_add(x, f4_conj(x))


def herm(x, y):
    s = 0
    for a, b in zip(x, y):
        s = f4_add(s, f4_mul(a, f4_conj(b)))
    return s


def Hval(x):
    return herm(x, x)


def wt(w):
    return sum(1 for c in w if c)


F4 = (0, 1, 2, 3)


def audit_classification():
    for x in (1, 2, 3):
        require(f4_mul(x, f4_conj(x)) == 1, f"norm failed x={x}")
    require(f4_mul(0, f4_conj(0)) == 0, "zero norm")
    for n in (1, 2, 3):
        for c in itertools.product(F4, repeat=n):
            require(Hval(c) == wt(c) % 2, f"H != wt mod 2 at {c}")
    return {"norm_unit_on_F4star": True, "H_eq_wt_mod_2_exhaustive_n_le_3": True}


# ---------------------------------------------------------------- coset splits
def audit_coset_splits():
    res = {}
    for m, expect in ((1, (1, 3)), (2, (6, 10)), (3, (28, 36)), (4, (120, 136))):
        ts = list(itertools.product(F4, repeat=m))
        # precompute W(t) = #{i: t_i != 0} mod 2 and, for each a, L_a(t) = Tr(sum t_i a_i)
        W = [sum(1 for ti in t if ti) % 2 for t in ts]
        seen = set()
        for h0 in (0, 1):
            for a in itertools.product(F4, repeat=m):
                counts = [0, 0]
                for idx, t in enumerate(ts):
                    lin = 0
                    for ti, ai in zip(t, a):
                        lin = f4_add(lin, f4_mul(ti, ai))
                    val = h0 ^ W[idx] ^ f4_trace(lin)
                    counts[val] += 1
                require(sorted(counts) == sorted(expect),
                        f"m={m} split mismatch h0={h0} a={a}: {counts}")
                seen.add(tuple(sorted(counts)))
        require(seen == {tuple(sorted(expect))}, f"m={m} split set wrong: {seen}")
        # zero coset of orthonormal U: even count = #{t: W(t)=0}
        e0 = sum(1 for w in W if w == 0)
        o0 = len(ts) - e0
        res[f"m{m}"] = {"split": list(expect), "zero_coset_even_odd": [e0, o0],
                        "diff": e0 - o0, "expected_diff": (-2) ** m}
        require(e0 - o0 == (-2) ** m, f"m={m} zero coset diff {e0-o0} != {(-2)**m}")
    return res


# ---------------------------------------------------------------- subspaces
def rref_subspaces(n, m):
    """All m-dim subspaces of F4^n as RREF generator matrices (lists of tuples)."""
    if m == 0:
        yield []
        return
    if m > n:
        return
    # choose pivot columns
    for pivots in itertools.combinations(range(n), m):
        free = [c for c in range(n) if c not in pivots]
        for vals in itertools.product(F4, repeat=m * len(free)):
            G = []
            it = iter(vals)
            for r in range(m):
                row = [0] * n
                row[pivots[r]] = 1
                for c in free:
                    row[c] = next(it)
                G.append(tuple(row))
            # RREF requires zeros above pivots in pivot columns: enforce by
            # construction order (pivots increasing, entries left of pivot zero)
            ok = True
            for r in range(m):
                for c in pivots[:r]:
                    if G[r][c] != 0:
                        ok = False
            if ok:
                yield G


def gram_det_nonzero(G):
    m = len(G)
    # Gaussian elimination over F4 on the Gram matrix
    M = [[herm(G[i], G[j]) for j in range(m)] for i in range(m)]
    det = 1
    for col in range(m):
        piv = None
        for r in range(col, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return False
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = f4_mul(det, 3)  # swap multiplies det by -1 = 3 in F4? (-1)=3? char2: -1=1
        det = f4_mul(det, M[col][col])
        inv = None
        for x in (1, 2, 3):
            if f4_mul(M[col][col], x) == 1:
                inv = x
        for r in range(col + 1, m):
            if M[r][col] != 0:
                f = f4_mul(M[r][col], inv)
                for c in range(col, m):
                    M[r][c] = f4_add(M[r][c], f4_mul(f, M[col][c]))
    return det != 0


def subspace_parity_diff(G):
    m = len(G)
    e = o = 0
    for msg in itertools.product(F4, repeat=m):
        w = [0] * len(G[0])
        for c, row in zip(msg, G):
            if c:
                for i in range(len(w)):
                    w[i] = f4_add(w[i], f4_mul(c, row[i]))
        if wt(w) % 2 == 0:
            e += 1
        else:
            o += 1
    return e - o, e, o


def audit_orientation_theorem():
    checked = 0
    for n in range(1, 5):
        for m in range(1, n + 1):
            for G in rref_subspaces(n, m):
                if gram_det_nonzero(G):
                    diff, e, o = subspace_parity_diff(G)
                    require(diff == (-2) ** m,
                            f"orientation theorem violated n={n} m={m} G={G}: diff={diff}")
                    checked += 1
    # random larger
    rng = random.Random(12345)
    for _ in range(300):
        n = rng.randint(5, 12)
        m = rng.randint(1, min(5, n))
        # random subspace via random generator, keep if nondegenerate
        G = [tuple(rng.choice(F4) for _ in range(n)) for _ in range(m)]
        # row-reduce to independent set
        basis = []
        for row in G:
            v = list(row)
            for b in basis:
                # eliminate
                piv = next((i for i in range(n) if b[i] != 0), None)
                if piv is not None and v[piv] != 0:
                    f = f4_mul(v[piv], next(x for x in (1, 2, 3) if f4_mul(b[piv], x) == 1))
                    v = [f4_add(a, f4_mul(f, bb)) for a, bb in zip(v, b)]
            if any(v):
                basis.append(tuple(v))
        if len(basis) < m:
            continue
        if gram_det_nonzero(basis):
            diff, e, o = subspace_parity_diff(basis)
            require(diff == (-2) ** m, f"random orientation violated m={m}: {diff}")
            checked += 1
    return {"nondegenerate_subspaces_checked": checked, "theorem": "#even-#odd = (-2)^m"}


# ---------------------------------------------------------------- codes
def codewords_of(G):
    k = len(G)
    n = len(G[0])
    words = []
    for msg in itertools.product(F4, repeat=k):
        w = [0] * n
        for c, row in zip(msg, G):
            if c:
                for i in range(n):
                    w[i] = f4_add(w[i], f4_mul(c, row[i]))
        words.append(tuple(w))
    return words


def rank_hermitian(G):
    """Rank of the Hermitian form restricted to span(G)."""
    m = len(G)
    M = [[herm(G[i], G[j]) for j in range(m)] for i in range(m)]
    rank = 0
    for col in range(m):
        piv = None
        for r in range(rank, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = next(x for x in (1, 2, 3) if f4_mul(M[rank][col], x) == 1)
        for r in range(m):
            if r != rank and M[r][col] != 0:
                f = f4_mul(M[r][col], inv)
                for c in range(m):
                    M[r][c] = f4_add(M[r][c], f4_mul(f, M[rank][c]))
        rank += 1
    return rank


def find_orthonormal_tuple(words, d, m):
    """Find m pairwise-Hermitian-orthogonal words of weight exactly d."""
    cands = [w for w in words if wt(w) == d]
    if m == 1:
        return [cands[0]] if cands else None
    # greedy with backtracking (small m)
    def rec(chosen, start):
        if len(chosen) == m:
            return chosen
        for i in range(start, len(cands)):
            w = cands[i]
            if all(herm(w, c) == 0 for c in chosen):
                r = rec(chosen + [w], i + 1)
                if r:
                    return r
        return None
    return rec([], 0)


def cut_bounds(m, M):
    if m == 1:
        return 3 * M // 4 - 3, 3 * M // 4
    if m == 2:
        return 5 * M // 8 - 1, 5 * M // 8 - 4
    if m == 3:
        return 9 * M // 16 - 9, 9 * M // 16
    if m == 4:
        return 17 * M // 32 - 1, 17 * M // 32 - 16
    raise ValueError(m)


def codewords_with_msgs(G):
    k = len(G)
    n = len(G[0])
    out = []
    for msg in itertools.product(F4, repeat=k):
        w = [0] * n
        for c, row in zip(msg, G):
            if c:
                for i in range(n):
                    w[i] = f4_add(w[i], f4_mul(c, row[i]))
        out.append((msg, tuple(w)))
    return out


def basis_of(words):
    """Extract an F4-linearly-independent basis from a list of words."""
    basis = []
    for w in words:
        v = list(w)
        for b in basis:
            piv = next((i for i in range(len(v)) if b[i] != 0), None)
            if piv is not None and v[piv] != 0:
                inv = next(x for x in (1, 2, 3) if f4_mul(b[piv], x) == 1)
                f = f4_mul(v[piv], inv)
                v = [f4_add(a, f4_mul(f, bb)) for a, bb in zip(v, b)]
        if any(v):
            # normalize pivot to 1
            piv = next(i for i in range(len(v)) if v[i] != 0)
            inv = next(x for x in (1, 2, 3) if f4_mul(v[piv], x) == 1)
            v = [f4_mul(inv, a) for a in v]
            basis.append(tuple(v))
    return basis


def msg_dot(x, g):
    s = 0
    for a, b in zip(x, g):
        s = f4_add(s, f4_mul(a, b))
    return s


def is_extendable(msgs_words, d):
    """Direct check: exists column g with x.g != 0 for every weight-d message x."""
    dim = len(msgs_words[0][0])
    min_msgs = [msg for msg, w in msgs_words if wt(w) == d]
    if not min_msgs:
        return True
    for g in itertools.product(F4, repeat=dim):
        if all(msg_dot(msg, g) != 0 for msg in min_msgs):
            return True
    return False


def audit_lemma_steps(G, stats):
    """Direct step-by-step audit of the extension-license lemma proof on code C."""
    mw = codewords_with_msgs(G)
    words = [w for _, w in mw]
    d = min(wt(w) for w in words if any(w))
    if d % 2 == 0:
        return
    k = len(G)
    # --- m=2 step: C non-extendable at d => orthonormal pair of weight-d words
    if not is_extendable(mw, d):
        stats["lemma_m2_nonext"] += 1
        pair = find_orthonormal_tuple(words, d, 2)
        require(pair is not None, f"m=2 lemma step failed n={len(G[0])} k={k} d={d} G={G}")
        stats["lemma_m2_confirmed"] += 1
        v1, v2 = pair
        # --- m=3 step: C1 = ker<v1,.>; if dist(C1)=d and C1 non-extendable,
        #     some min word w3 of C1 has <v2,w3>=0 (=> orthonormal triple)
        C1 = [w for w in words if herm(v1, w) == 0]
        b1 = basis_of(C1)
        if b1:
            mw1 = codewords_with_msgs(b1)
            d1 = min(wt(w) for _, w in mw1 if any(w))
            if d1 == d and not is_extendable(mw1, d):
                stats["lemma_m3_nonext"] += 1
                w3s = [w for _, w in mw1 if wt(w) == d and herm(v2, w) == 0]
                require(w3s, f"m=3 lemma step failed n={len(G[0])} k={k} d={d}")
                stats["lemma_m3_confirmed"] += 1
                w3 = w3s[0]
                # --- m=4 step: C2 = C1 ∩ ker<v2,.>; same pattern with v3=w3
                C2 = [w for w in C1 if herm(v2, w) == 0]
                b2 = basis_of(C2)
                if b2:
                    mw2 = codewords_with_msgs(b2)
                    d2 = min(wt(w) for _, w in mw2 if any(w))
                    if d2 == d and not is_extendable(mw2, d):
                        stats["lemma_m4_nonext"] += 1
                        w4s = [w for _, w in mw2 if wt(w) == d and herm(w3, w) == 0]
                        require(w4s, f"m=4 lemma step failed n={len(G[0])} k={k} d={d}")
                        stats["lemma_m4_confirmed"] += 1


def audit_code(G, maxdist, n, k, stats):
    """Audit one code. maxdist[(nn,kk)] = max dist over enumerated universe."""
    words = codewords_of(G)
    M = 4 ** k
    d = min(wt(w) for w in words if any(w))
    dists = {}
    Neven = sum(1 for w in words if wt(w) % 2 == 0 and any(w))
    Nodd = sum(1 for w in words if wt(w) % 2 == 1)
    rank = rank_hermitian(G)
    stats["codes"] += 1
    # m=1 case split soundness
    has_odd = Nodd > 0
    if has_odd:
        B0, B1 = cut_bounds(1, M)
        require(Neven <= B0 and Nodd <= B1,
                f"m=1 cut violated n={n} k={k} G={G}: Neven={Neven}>{B0} or Nodd={Nodd}>{B1}")
        stats["m1_odd_checked"] += 1
    else:
        require(2 * k <= n, f"all-even code with 2k>n: n={n} k={k}")
        stats["m1_even_checked"] += 1
    # cut soundness for all m <= rank
    for m in range(1, min(4, rank) + 1):
        if k < m:
            break
        B0, B1 = cut_bounds(m, M)
        require(Neven <= B0 and Nodd <= B1,
                f"m={m} cut violated (rank={rank}) n={n} k={k}: Neven={Neven} B0={B0} Nodd={Nodd} B1={B1}")
        stats[f"m{m}_sound_checked"] += 1
    # lemma: licenses => orthonormal tuple
    if d % 2 == 1:
        for m in (2, 3, 4):
            if k < m:
                break
            ok = True
            for j in range(0, m - 1):
                kk = k - j
                if kk < 1 or (n + 1, kk) not in maxdist or maxdist[(n + 1, kk)] > d:
                    ok = False
                    break
            if not ok:
                continue
            stats[f"lemma_m{m}_hypotheses"] += 1
            tup = find_orthonormal_tuple(words, d, m)
            require(tup is not None,
                    f"LEMMA m={m} FAILED n={n} k={k} d={d} G={G}")
            require(rank >= m, f"rank {rank} < {m} despite lemma n={n} k={k}")
            stats[f"lemma_m{m}_confirmed"] += 1
    return d


def systematic_codes(n, k):
    """All systematic [I_k | A] generator matrices."""
    for vals in itertools.product(F4, repeat=k * (n - k)):
        G = []
        it = iter(vals)
        for r in range(k):
            row = [0] * n
            row[r] = 1
            for c in range(k, n):
                row[c] = next(it)
            G.append(tuple(row))
        yield G


def audit_universe():
    stats = {"codes": 0, "m1_odd_checked": 0, "m1_even_checked": 0,
             "m1_sound_checked": 0, "m2_sound_checked": 0, "m3_sound_checked": 0,
             "m4_sound_checked": 0, "lemma_m2_hypotheses": 0, "lemma_m2_confirmed": 0,
             "lemma_m3_hypotheses": 0, "lemma_m3_confirmed": 0,
             "lemma_m4_hypotheses": 0, "lemma_m4_confirmed": 0,
             "lemma_m2_nonext": 0, "lemma_m3_nonext": 0, "lemma_m4_nonext": 0}
    # universe: n<=6, k<=3 (n=6,k=3 sampled), plus n<=5 fully for license checks
    maxdist = {}
    allcodes = []  # (n, k, G)
    for n in range(1, 7):
        for k in range(1, min(3, n) + 1):
            if n == 6 and k == 3:
                rng = random.Random(999)
                gen = (None for _ in range(0))
                codes = []
                for _ in range(4000):
                    A = [[rng.choice(F4) for _ in range(n - k)] for _ in range(k)]
                    G = [tuple([1 if c == r else 0 for c in range(k)] + A[r]) for r in range(k)]
                    codes.append(G)
            else:
                codes = list(systematic_codes(n, k))
            for G in codes:
                allcodes.append((n, k, G))
    # first pass: max dist per (n,k)
    for (n, k, G) in allcodes:
        words = codewords_of(G)
        d = min(wt(w) for w in words if any(w))
        key = (n, k)
        if key not in maxdist or d > maxdist[key]:
            maxdist[key] = d
    # second pass: full audit (license checks need n+1 <= 6 => restrict lemma audit to n<=5)
    for (n, k, G) in allcodes:
        audit_lemma_steps(G, stats)
        if n <= 5:
            audit_code(G, maxdist, n, k, stats)
        else:
            # soundness-only audit (no license data at n+1=7)
            words = codewords_of(G)
            M = 4 ** k
            Neven = sum(1 for w in words if wt(w) % 2 == 0 and any(w))
            Nodd = sum(1 for w in words if wt(w) % 2 == 1)
            rank = rank_hermitian(G)
            stats["codes"] += 1
            if Nodd > 0:
                B0, B1 = cut_bounds(1, M)
                require(Neven <= B0 and Nodd <= B1, f"m=1 violated n={n} k={k}")
                stats["m1_odd_checked"] += 1
            else:
                require(2 * k <= n, f"all-even 2k>n n={n} k={k}")
                stats["m1_even_checked"] += 1
            for m in range(1, min(4, rank) + 1):
                if k < m:
                    break
                B0, B1 = cut_bounds(m, M)
                require(Neven <= B0 and Nodd <= B1,
                        f"m={m} cut violated n={n} k={k} rank={rank}")
                stats[f"m{m}_sound_checked"] += 1
    return stats, maxdist


def audit_known_codes():
    res = {}
    # Hexacode [6,3,4]_4, Hermitian self-dual
    G = [(1, 0, 0, 1, 2, 2), (0, 1, 0, 2, 1, 2), (0, 0, 1, 2, 2, 1)]
    words = codewords_of(G)
    d = min(wt(w) for w in words if any(w))
    require(d == 4, f"hexacode dist {d} != 4")
    require(all(herm(a, b) == 0 for a in G for b in G), "hexacode not Hermitian self-orthogonal")
    Neven = sum(1 for w in words if wt(w) % 2 == 0 and any(w))
    Nodd = sum(1 for w in words if wt(w) % 2 == 1)
    require(Nodd == 0, "hexacode has odd words?")
    require(2 * 3 <= 6, "hexacode 2k>n?")
    res["hexacode_6_3_4"] = {"dist": d, "self_dual_hermitian": True,
                             "Neven": Neven, "Nodd": Nodd, "all_even_2k<=n": True}
    # [5,2,4]_4 : search
    found = None
    for G in systematic_codes(5, 2):
        words = codewords_of(G)
        dd = min(wt(w) for w in words if any(w))
        if dd == 4:
            found = G
            break
    require(found is not None, "no [5,2,4]_4 found")
    words = codewords_of(found)
    Neven = sum(1 for w in words if wt(w) % 2 == 0 and any(w))
    Nodd = sum(1 for w in words if wt(w) % 2 == 1)
    rank = rank_hermitian(found)
    for m in range(1, min(4, rank) + 1):
        B0, B1 = cut_bounds(m, 16)
        require(Neven <= B0 and Nodd <= B1, f"[5,2,4] m={m} cut violated")
    res["code_5_2_4"] = {"G": [list(r) for r in found], "Neven": Neven, "Nodd": Nodd,
                         "rank": rank, "cuts_hold": True}
    # random codes n in 6..14, k in 2..5
    rng = random.Random(777)
    checked = 0
    for _ in range(400):
        n = rng.randint(6, 14)
        k = rng.randint(2, min(5, n - 1))
        G = [tuple([1 if c == r else 0 for c in range(k)] +
                   [rng.choice(F4) for _ in range(n - k)]) for r in range(k)]
        words = codewords_of(G)
        M = 4 ** k
        Neven = sum(1 for w in words if wt(w) % 2 == 0 and any(w))
        Nodd = sum(1 for w in words if wt(w) % 2 == 1)
        rank = rank_hermitian(G)
        if Nodd > 0:
            B0, B1 = cut_bounds(1, M)
            require(Neven <= B0 and Nodd <= B1, f"random m=1 violated n={n} k={k}")
        else:
            require(2 * k <= n, f"random all-even 2k>n n={n} k={k}")
        for m in range(1, min(4, rank) + 1):
            if k < m:
                break
            B0, B1 = cut_bounds(m, M)
            require(Neven <= B0 and Nodd <= B1,
                    f"random m={m} cut violated n={n} k={k} rank={rank} Neven={Neven} Nodd={Nodd}")
        checked += 1
    res["random_codes_checked"] = checked
    return res


def main():
    report = {"check": "f4_math_audit", "status": "PASS"}
    report["classification"] = audit_classification()
    report["coset_splits"] = audit_coset_splits()
    report["orientation_theorem"] = audit_orientation_theorem()
    stats, maxdist = audit_universe()
    report["universe_audit"] = stats
    report["known_codes"] = audit_known_codes()
    sys.stdout.write(json.dumps(report, sort_keys=True, indent=1) + "\n")


if __name__ == "__main__":
    main()
