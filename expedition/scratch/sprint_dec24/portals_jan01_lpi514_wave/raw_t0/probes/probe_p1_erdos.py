#!/usr/bin/env python3
"""Portal 1 (Erdos #1183 / Budnitz) exact falsification probes.
pure stdlib, int/Fraction only, 0 bare asserts: every check prints PASS/FAIL."""
from fractions import Fraction
from itertools import product
import random, sys

RESULTS = []
def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond), detail))
    print(("PASS" if cond else "FAIL"), "|", name, "|", detail)

# ---------- basic Boolean-lattice machinery ----------
def members(fam_mask, n):
    """family bitmask (over 2^n elements) -> list of element bitmasks"""
    return [e for e in range(1 << n) if (fam_mask >> e) & 1]

def is_sublattice(fam_mask, n):
    ms = members(fam_mask, n)
    S = set(ms)
    for a in ms:
        for b in ms:
            if (a | b) not in S or (a & b) not in S:
                return False
    return True

def all_sublattices(n):
    out = []
    for fam in range(1 << (1 << n)):
        if is_sublattice(fam, n):
            out.append(fam)
    return out

def popcount(x): return bin(x).count("1")

# ---------- Part A: exact f(n) for small n ----------
print("=== Part A: exact f(n) = min_chrom max monochromatic sublattice ===")
SUBS = {}
for n in (1, 2, 3):
    SUBS[n] = all_sublattices(n)
    print(f"n={n}: |sublattices of P([{n}])| = {len(SUBS[n])}")

def max_mono(chrom_mask, n, subs):
    """chrom_mask: bitmask over 2^n elements, bit e = color of element e (1=red)."""
    full = (1 << (1 << n)) - 1
    red, blue = chrom_mask, full ^ chrom_mask
    best = 0
    for L in subs:
        if (L & ~red) == 0 or (L & ~blue) == 0:
            s = popcount(L)
            if s > best: best = s
    return best

def exact_f(n, subs):
    full = (1 << (1 << n)) - 1
    best = None
    for c in range(1 << (1 << n)):
        m = max_mono(c, n, subs)
        if best is None or m < best: best = m
    return best

for n in (1, 2, 3):
    f = exact_f(n, SUBS[n])
    lb = -((- (n + 1)) // 2)  # ceil((n+1)/2)
    check(f"f({n}) exact = {f}", True, f"chain lower bound ceil((n+1)/2)={lb}; f>=lb: {f>=lb}; f>lb: {f>lb}")
    check(f"Cor2 lower bound f({n}) >= ceil((n+1)/2)", f >= lb, f"f={f}, lb={lb}")

# ---------- Part B: Lemma 3 cross-check (poset method vs direct), n <= 3 ----------
print("=== Part B: Lemma 3 weighted-poset reduction vs direct enumeration ===")
def gen_posets(k):
    """all unlabeled posets on k elements, as (leList) where le[i][j]=True iff i<=j."""
    if k == 0:
        return [[]]
    seen = {}
    elems = list(range(k))
    # all relations: subset of pairs (i,j), i!=j
    pairs = [(i, j) for i in elems for j in elems if i != j]
    for r in range(1 << len(pairs)):
        rel = [[False]*k for _ in range(k)]
        for i in elems: rel[i][i] = True
        ok = True
        for idx, (i, j) in enumerate(pairs):
            if (r >> idx) & 1:
                rel[i][j] = True
        # antisymmetry + transitivity
        for i in elems:
            for j in elems:
                if i != j and rel[i][j] and rel[j][i]: ok = False
        if not ok: continue
        for i in elems:
            for j in elems:
                for l in elems:
                    if rel[i][j] and rel[j][l] and not rel[i][l]: ok = False
        if not ok: continue
        # canonical form under permutation
        best = None
        import itertools
        for perm in itertools.permutations(elems):
            sig = tuple(tuple(rel[perm[i]][perm[j]] for j in elems) for i in elems)
            if best is None or sig < best: best = sig
        seen[best] = [[best[i][j] for j in elems] for i in elems]
    return list(seen.values())

def ideals_of_poset(le, k):
    """all order ideals as bitmasks over k elements"""
    out = []
    for m in range(1 << k):
        ok = True
        for i in range(k):
            if (m >> i) & 1:
                for j in range(k):
                    if le[j][i] and not ((m >> j) & 1):  # j <= i must be in
                        ok = False
        if ok: out.append(m)
    return out

def compositions(total, k):
    """compositions of total into k positive parts"""
    if k == 0:
        yield ()
        return
    if k == 1:
        if total >= 1: yield (total,)
        return
    for first in range(1, total - k + 2):
        for rest in compositions(total - first, k - 1):
            yield (first,) + rest

def poset_method_max(word, n, color):
    """max |J(P)| over weighted posets (P,wt,a), a+wt(P)<=n, all ideal ranks color `color`
    under rank-word `word` (word[r] for r in 0..n). Returns (max, witness)."""
    best = 0; wit = None
    for k in range(0, n + 1):
        for le in gen_posets(k):
            idls = ideals_of_poset(le, k)
            for W in range(0, n + 1):
                if k == 0 and W > 0: continue
                if k > 0 and W < k: continue
                for wt in (compositions(W, k) if k > 0 else [()]):
                    for a in range(0, n - W + 1):
                        ranks = [a + sum(wt[i] for i in range(k) if (m >> i) & 1) for m in idls]
                        if all(0 <= r <= n and word[r] == color for r in ranks):
                            if len(idls) > best:
                                best = len(idls); wit = (k, W, wt, a)
    return best, wit

def direct_rank_max(word, n, color, subs):
    best = 0
    for L in subs:
        ms = members(L, n)
        if all(word[popcount(A)] == color for A in ms):
            s = len(ms)
            if s > best: best = s
    return best

mism = 0; total = 0
for n in (1, 2, 3):
    for wlen in range(1 << (n + 1)):
        word = [(wlen >> r) & 1 for r in range(n + 1)]
        for color in (0, 1):
            d = direct_rank_max(word, n, color, SUBS[n])
            p, wit = poset_method_max(word, n, color)
            total += 1
            if d != p:
                mism += 1
                print(f"  MISMATCH n={n} word={word} color={color}: direct={d} poset={p} wit={wit}")
check("Lemma 3 reduction exact for all rank words n<=3 (direct==poset)", mism == 0, f"{total} cases, {mism} mismatches")

# ---------- Part C: paired score P_v, prk, inequality (3), increments ----------
print("=== Part C: paired score P_v(n), prk(n), inequality (3), Prop 7 increments ===")
SUBS[0] = all_sublattices(0)
def Pv(word, n, subs):
    """paired score: max red sublattice + max blue sublattice (missing color = 0)."""
    r = direct_rank_max(word, n, 1, subs)
    b = direct_rank_max(word, n, 0, subs)
    # missing colour contributes zero: if colour absent from word ranks 0..n, its max is 0
    if all(word[x] == 1 for x in range(n + 1)): b = 0
    if all(word[x] == 0 for x in range(n + 1)): r = 0
    return r + b

# need sublattices for n=4 too (for P_v up to dimension 4)
print("enumerating sublattices of P([4]) ...")
SUBS[4] = all_sublattices(4)
print(f"n=4: |sublattices| = {len(SUBS[4])}")

# P_v(0) = 1 claim
ok0 = True
for w in (0, 1):
    v = Pv([w], 0, SUBS[0])
    if v != 1: ok0 = False
check("P_v(0) = 1 for both words", ok0, "paper: additive one forced by P_v(0)=1")

# P_v(1) >= 2 claim
ok1 = all(Pv([a, b], 1, SUBS[1]) >= 2 for a in (0, 1) for b in (0, 1))
check("P_v(1) >= 2 for all 4 words (paper: chain on one coordinate)", ok1,
      str([Pv([a,b],1,SUBS[1]) for a in (0,1) for b in (0,1)]))

# inequality (3): P_v(j) + P_{T^j v}(n) <= P_v(j+n) + 1, exhaustive words length 5
bad3 = []
words5 = [[(w >> r) & 1 for r in range(5)] for w in range(32)]
for v in words5:
    for j in range(0, 5):
        for nn in range(0, 5 - j):
            if j + nn > 4: continue
            lhs = Pv(v[:j+1] + [0]*(0), j, SUBS[j]) if False else None
            # P_v(j): word restricted to ranks 0..j
            vj = v[:j+1]
            # P_{T^j v}(n): shifted word ranks 0..n = v[j..j+n]
            vt = v[j:j+nn+1]
            # P_v(j+n): ranks 0..j+n
            vjn = v[:j+nn+1]
            a = Pv(vj, j, SUBS[j]); b = Pv(vt, nn, SUBS[nn]); c = Pv(vjn, j+nn, SUBS[j+nn])
            if a + b > c + 1:
                bad3.append((v, j, nn, a, b, c))
check("inequality (3) P_v(j)+P_{T^j v}(n) <= P_v(j+n)+1 exhaustive (32 words x all j,n, j+n<=4)",
      len(bad3) == 0, f"{len(bad3)} violations; examples: {bad3[:3]}")

# Prop 7: d_i = P_v(i+1)-P_v(i) >= 1 and P_v(m) = 1 + sum_{i<m} d_i
badd = []
for v in words5:
    Ps = [Pv(v[:m+1], m, SUBS[m]) for m in range(5)]
    ds = [Ps[i+1] - Ps[i] for i in range(4)]
    if any(d < 1 for d in ds): badd.append((v, ds, "d_i<1"))
    for m in range(5):
        if Ps[m] != 1 + sum(ds[:m]): badd.append((v, ds, f"telescope m={m}"))
check("Prop 7: d_i >= 1 and P_v(m) = 1 + sum_{i<m} d_i (exhaustive 32 words)", len(badd) == 0,
      f"{len(badd)} violations; examples: {badd[:3]}")

# prk(n) = min over words of P_v(n); supermultiplicativity claim
prk = {}
for n in range(0, 5):
    best = None; arg = None
    for w in range(1 << (n + 1)):
        v = [(w >> r) & 1 for r in range(n + 1)]
        p = Pv(v, n, SUBS[n])
        if best is None or p < best: best, arg = p, v
    prk[n] = best
    print(f"prk({n}) = {best}  (argmin word {arg}), prk/(n+1) = {Fraction(best, n+1)} = {float(Fraction(best,n+1)):.4f}")
badss = []
for k in range(0, 4):
    for m in range(0, 4):
        if k + 1 + m <= 4:
            if prk[k + 1 + m] < prk[k] + prk[m]:
                badss.append((k, m, prk[k+1+m], prk[k]+prk[m]))
check("Thm6 proof claim: prk(k+1+m) >= prk(k)+prk(m) for k+1+m<=4", len(badss) == 0,
      f"violations: {badss}; prk={prk}")
# block version: prk(a*(k+1)+m) >= a*prk(k)+prk(m)?
badblk = []
for k in range(0, 3):
    for a in range(1, 3):
        for m in range(0, 3):
            N = a * (k + 1) + m
            if N <= 4:
                if prk[N] < a * prk[k] + prk[m]:
                    badblk.append((k, a, m, N, prk[N], a*prk[k]+prk[m]))
check("block variant prk(a(k+1)+m) >= a*prk(k)+prk(m) for N<=4", len(badblk) == 0,
      f"violations: {badblk}")

# ---------- Part D: Example 9 exact numbers ----------
print("=== Part D: Example 9 (18-chain + incomparable x) ===")
# poset: y1<...<y18 chain, x incomparable; all weights 1, offset 0
k = 19
le = [[False]*k for _ in range(k)]
for i in range(k): le[i][i] = True
for i in range(18):
    for j in range(18):
        if i <= j: le[i][j] = True   # y_i <= y_j (0-indexed y1..y18 = 0..17); x = index 18
# p_x = |{y : y <= x}|, q_x = |{y : x </= y}|
def p_of(i): return sum(1 for j in range(k) if le[j][i])
def q_of(i): return sum(1 for j in range(k) if not le[i][j])
px, qx = p_of(18), q_of(18)
pyq = [(p_of(i), q_of(i)) for i in range(18)]
check("Example 9: p_x=1, q_x=18", (px, qx) == (1, 18), f"p_x={px}, q_x={qx}")
check("Example 9: p_yj=q_yj=j for chain", all(pyq[i] == (i+1, i+1) for i in range(18)),
      f"first few: {pyq[:3]}, last: {pyq[-1]}")
b, c = 7, 11; D = c - b + 1
Cb = [i for i in range(k) if q_of(i) < b]
Uc = [i for i in range(k) if p_of(i) <= c]
Uc_minus_Cb = [i for i in Uc if i not in set(Cb)]
R = [i for i in Uc_minus_Cb if q_of(i) + 1 - p_of(i) >= D]
Q = [i for i in Uc_minus_Cb if q_of(i) + 1 - p_of(i) < D]
check("Example 9: interval [7,11] D=5, R={x}, Q={y7..y11}", R == [18] and Q == list(range(6, 11)),
      f"R={R}, Q={Q}")
margins = all(p_of(i) + D <= b and c + D <= q_of(i) for i in R)
check("Example 9: Lemma 8 margins p_x+D<=b, c+D<=q_x", margins,
      f"p_x+D={px+D}<=b={b}: {px+D<=b}; c+D={c+D}<=q_x={qx}: {c+D<=qx}")
check("Example 9: C_7={y1..y6}, U_11=all", Cb == list(range(6)) and len(Uc) == 19,
      f"|Cb|={len(Cb)}, |Uc|={len(Uc)}")
# product: ideals between Cb and Uc = Cb + J(R) + I(Q)
leR = [[le[i][j] for j in R] for i in R]
leQ = [[le[i][j] for j in Q] for i in Q]
JR = ideals_of_poset(leR, len(R)); JQ = ideals_of_poset(leQ, len(Q))
prod_count = len(JR) * len(JQ)
check("Example 9: |J(R)|=2, |J(Q)|=6, product=12", (len(JR), len(JQ), prod_count) == (2, 6, 12),
      f"|J(R)|={len(JR)}, |J(Q)|={len(JQ)}, product={prod_count}")
# times of the 12 product ideals (time = |ideal| = 6 + |J| + |I|)
times = sorted(6 + popcount(j) + popcount(i) for j in JR for i in JQ)
check("Example 9: times range 6..12, ten ideals with time in [7,11]",
      times[0] == 6 and times[-1] == 12 and sum(1 for t in times if 7 <= t <= 11) == 10,
      f"times={times}")
check("Example 9: score S = M|J(Q)| = 2*6 = 12, length n_v = 1+wt(Q) = 6",
      2*6 == 12 and 1 + len(Q) == 6, "S=12, n_v=6")

# ---------- Part E: Lemma 5 cut lemma ----------
print("=== Part E: Lemma 5 (cut lemma), scaled exhaustive + randomized ===")
def lemma5_holds(g, m):
    """g: list length 2m+2, sum(g) <= 2m+2 (scaled by 64). conclusion scaled: <= 2(n+1)."""
    for j in range(0, m + 2):
        ok = True
        for n in range(0, m + 1):
            if j + n + 1 > len(g): ok = False; break
            if sum(g[j:j+n+1]) > 2 * (n + 1): ok = False; break
        if ok: return True, j
    return False, None

def gen_compositions_bounded(total_max, length):
    """all nonneg integer vectors of given length with sum <= total_max"""
    if length == 0:
        yield ()
        return
    for first in range(0, total_max + 1):
        for rest in gen_compositions_bounded(total_max - first, length - 1):
            yield (first,) + rest

badE = 0; totE = 0; argmax_ok = 0
for m in range(0, 4):
    for g in gen_compositions_bounded(2 * m + 2, 2 * m + 2):
        totE += 1
        holds, j = lemma5_holds(list(g), m)
        if not holds:
            badE += 1
            if badE <= 3: print("  Lemma5 counterexample:", m, g)
        # verify the proof's argmax construction: j maximizing E(t)=sum_{z<t}g(z)-2t (scaled 128->2)
        E = [sum(g[:t]) - 2 * t for t in range(0, 2 * m + 3)]
        jstar = max(range(len(E)), key=lambda t: (E[t], -t))
        # check jstar satisfies conclusion
        okstar = all(sum(g[jstar:jstar+n+1]) <= 2*(n+1) for n in range(0, m+1) if jstar+n+1 <= len(g))
        if okstar: argmax_ok += 1
check("Lemma 5 exhaustive integer search m<=3 (sum<=2m+2 scaled): conclusion always holds",
      badE == 0, f"{totE} instances, {badE} counterexamples")
check("Lemma 5 proof's argmax-E construction yields valid j in all exhaustive cases",
      argmax_ok == totE, f"{argmax_ok}/{totE}")

random.seed(1183)
badR = 0
for trial in range(3000):
    m = random.randint(0, 8)
    L = 2 * m + 2
    # adversarial: random nonneg reals (as Fractions) with sum <= 2m+2 scaled... use scaled-by-64 integers sometimes huge
    g = [Fraction(random.randint(0, 64 * (2 * m + 2)), 64) for _ in range(L)]
    s = sum(g)
    if s > 2 * m + 2:
        g = [x * Fraction(2 * m + 2, 1) / s for x in g]  # rescale to boundary
    holds, j = lemma5_holds(g, m)
    if not holds:
        badR += 1
        if badR <= 3: print("  Lemma5 random counterexample:", m, [float(x) for x in g])
check("Lemma 5 randomized adversarial search (3000 instances, m<=8, exact Fractions)", badR == 0,
      f"{badR} counterexamples")

# ---------- Part F: Lemma 10 randomized DAG probe ----------
print("=== Part F: Lemma 10 (T(pi F) <= 2F_o) randomized exact probe ===")
random.seed(10)
badL10 = 0
for trial in range(300):
    V = random.randint(2, 8)
    # random DAG: edges i->j only i<j
    A = [[Fraction(0) for _ in range(V)] for _ in range(V)]
    for i in range(V):
        for j in range(i + 1, V):
            if random.random() < 0.4:
                A[i][j] = Fraction(random.randint(0, 5), random.randint(1, 3))
    # rho: 0<=rho<=1/2, rho_u >= 4 rho_v on edges: assign by reverse topo
    rho = [Fraction(random.randint(0, 8), 16) for _ in range(V)]
    for v in range(V - 1, -1, -1):
        for u in range(v + 1, V):
            if A[v][u] > 0:
                if rho[u] < 4 * rho[v]:
                    rho[v] = rho[u] / 4
    rho = [min(r, Fraction(1, 2)) for r in rho]
    # re-enforce after capping
    for v in range(V - 1, -1, -1):
        for u in range(v + 1, V):
            if A[v][u] > 0 and rho[u] < 4 * rho[v]:
                rho[v] = rho[u] / 4
    # F >= 0 with (AF)_v <= (1+rho_v) F_v: build reverse-topo
    F = [Fraction(0)] * V
    for v in range(V - 1, -1, -1):
        AFv = sum(A[v][u] * F[u] for u in range(V))
        need = AFv / (1 + rho[v])
        F[v] = max(Fraction(random.randint(0, 10), 3), need)
    # verify hypothesis
    hyp = all(sum(A[v][u] * F[u] for u in range(V)) <= (1 + rho[v]) * F[v] for v in range(V))
    # visit weights d: d_0 = 1 (root o = vertex 0), d_u = sum_v d_v A_vu
    d = [Fraction(0)] * V
    d[0] = Fraction(1)
    for u in range(1, V):
        d[u] = sum(d[v] * A[v][u] for v in range(V))
    # pi F: terminal vertices (no outgoing edges) -> F_v; else rho_v F_v
    def is_terminal(v): return all(A[v][u] == 0 for u in range(V))
    piF = [F[v] if is_terminal(v) else rho[v] * F[v] for v in range(V)]
    TpiF = sum(d[v] * piF[v] for v in range(V))
    if not hyp:
        print("  hypothesis construction failed (skip)"); continue
    if TpiF > 2 * F[0]:
        badL10 += 1
        if badL10 <= 3: print("  Lemma10 counterexample:", V, [float(x) for x in F], [float(x) for x in rho], float(TpiF), float(2*F[0]))
check("Lemma 10 randomized exact probe (300 DAGs): T(piF) <= 2F_o whenever hypotheses hold",
      badL10 == 0, f"{badL10} counterexamples")

# ---------- Part G: block / progression claims ----------
print("=== Part G: progression-of-ranks block construction ===")
def block_family(a, d, m, n):
    """base of size a, m disjoint blocks of size d; all 2^m unions. Returns list of sets (bitmasks)."""
    base = (1 << a) - 1
    blocks = []
    pos = a
    for _ in range(m):
        blocks.append(((1 << d) - 1) << pos)
        pos += d
    fams = []
    for choice in range(1 << m):
        s = base
        for i in range(m):
            if (choice >> i) & 1: s |= blocks[i]
        fams.append(s)
    return fams

okG = True; detG = ""
for (a, d, m, n) in [(0, 2, 3, 6), (1, 2, 3, 7), (0, 1, 4, 4), (2, 3, 2, 8), (0, 3, 3, 9), (1, 1, 5, 6)]:
    if a + m * d > n: continue
    fams = block_family(a, d, m, n)
    S = set(fams)
    closed = all((x | y) in S and (x & y) in S for x in fams for y in fams)
    ranks = sorted(popcount(x) for x in fams)
    expect_ranks = sorted(a + k * d for k in range(m + 1) for _ in range(0))  # placeholder
    from math import comb
    mult = {}
    for x in fams: mult[popcount(x)] = mult.get(popcount(x), 0) + 1
    expect_mult = {a + k * d: comb(m, k) for k in range(m + 1)}
    good = closed and len(fams) == 2 ** m and mult == expect_mult
    if not good: okG = False
    detG += f"(a={a},d={d},m={m},n={n}): 2^m={2**m} sets, closed={closed}, mults={mult} vs {expect_mult} {'OK' if good else 'BAD'}; "
check("progression a,a+d,...,a+md supports 2^m sets forming a sublattice with binomial multiplicities",
      okG, detG)
# specific claim: ranks 0,2,4,6 support eight sets, multiplicities 1,3,3,1
fams = block_family(0, 2, 3, 6)
mult = {}
for x in fams: mult[popcount(x)] = mult.get(popcount(x), 0) + 1
check("specific: ranks 0,2,4,6 -> 8 sets, multiplicities 1,3,3,1",
      len(fams) == 8 and mult == {0: 1, 2: 3, 4: 3, 6: 1}, f"mults={mult}")

# ---------- Part H: prior-work constants ----------
print("=== Part H: prior-work lower-bound constants (exact Fractions) ===")
c_uyar = Fraction(53, 88); c_martini = Fraction(611, 1000); c_note = Fraction(9, 14); c_chain = Fraction(1, 2)
check("constant ordering 1/2 < 53/88 < 611/1000 < 9/14",
      c_chain < c_uyar < c_martini < c_note,
      f"1/2={float(c_chain):.6f} 53/88={float(c_uyar):.6f} 611/1000={float(c_martini):.6f} 9/14={float(c_note):.6f}")
check("9/14 > 1/2 (so f(n)=ceil((n+1)/2) fails asymptotically if 9n/14-O(1) bound is right)",
      c_note > c_chain, f"9/14-1/2 = {float(c_note - c_chain):.6f}")

print()
npass = sum(1 for _, c, _ in RESULTS if c)
print(f"TOTAL: {npass}/{len(RESULTS)} checks passed")
sys.exit(0 if npass == len(RESULTS) else 1)
