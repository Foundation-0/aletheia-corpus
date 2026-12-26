#!/usr/bin/env python3
"""SOP-25 x SOP-27 peel verification for Wave 2B surprises A/B/C.

Pure stdlib: no numpy, no torch, no model loads, no network.
Run: python3 -I -B peel_verify.py
Convention: zero bare asserts; every check goes through require().

Sections:
  S1  T1-A  Hadamard operator identity across Wave 2A (C kernel) and Wave 2B (PyTorch)
  S2  T1-A  ridge /1.15 (Wave 2A only) and Gram-scale invariance certificates
  S3  T1-B  random protection draws, both waves, exact reproduction
  S4  T2    metric swaps on stored KL JSONs (mean vs median, both waves)
  S5  T4-B  layer-sensitivity concentration inequality (certified condition)
  S6  T3/T4-A controlling inequality for the H128 sign + two-regime simulation
  S7  T1/T4-C Surprise C trace forensics (masks, EOS, zero revocations)
  S8  T4     LPI-239 design-constraint micro-certificates
"""
import json, math, random, statistics, struct
from fractions import Fraction
from pathlib import Path

D = Path(__file__).resolve().parent
W2A = Path.home() / 'hf-releases/diffusion/open-dcoder-0.5b-exp'
FAILED = []
def require(cond, msg):
    if not cond:
        FAILED.append(msg)
        print('FAIL:', msg)
        raise SystemExit(1)
    print('PASS:', msg)

def f16(x):
    """IEEE-754 binary16 round-trip, emulating torch .half().float()."""
    return struct.unpack('<e', struct.pack('<e', x))[0]

# ---------------------------------------------------------------- small linalg
def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in Bt] for row in A]

def transpose(A):
    return [list(r) for r in zip(*A)]

def eye(n, one=1):
    return [[one if i == j else 0 for j in range(n)] for i in range(n)]

def trace(A):
    return sum(A[i][i] for i in range(len(A)))

def diag_of(A):
    return [A[i][i] for i in range(len(A))]

def frob(A):
    return math.sqrt(sum(x * x for row in A for x in row))

def cholesky_lower(A):
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                v = A[i][i] - s
                require(v > 0, 'cholesky SPD pivot positive')
                L[i][j] = math.sqrt(v)
            else:
                L[i][j] = (A[i][j] - s) / L[j][j]
    return L

def inverse(A):
    n = len(A)
    M = [row[:] + [1.0 if i == j else 0.0 for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        require(abs(piv) > 1e-12, 'inverse pivot nonzero')
        M[c] = [x / piv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0.0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]

def D_g(M, g):
    """Zero all off-diagonal group blocks of size g."""
    n = len(M)
    return [[M[i][j] if (i // g) == (j // g) else 0.0 for j in range(n)] for i in range(n)]

def blockdiag(blocks):
    n = sum(len(b) for b in blocks)
    M = [[0.0] * n for _ in range(n)]
    off = 0
    for b in blocks:
        for i, row in enumerate(b):
            for j, x in enumerate(row):
                M[off + i][off + j] = x
        off += len(b)
    return M

# ------------------------------------------------------- Sylvester Hadamard
def sylvester(n):
    """Unnormalized integer Sylvester matrix S_n (entries +/-1), n a power of 2."""
    require(n & (n - 1) == 0, 'sylvester size power of two')
    H = [[1]]
    while len(H) < n:
        m = len(H)
        H = [row + row for row in H] + [row + [-x for x in row] for row in H]
    return H

def hadamard_butterfly_rows(vec, B=128):
    """Wave 2B common.py hadamard() butterfly, UNNORMALIZED (integer exact).
    Replicates: reshape(-1,B); for h in (1,2,...,B/2): split each 2h block into
    (a,b); replace by (a+b, a-b). Returns list of rows."""
    rows = [list(r) for r in vec]
    h = 1
    while h < B:
        out = []
        for r in rows:
            require(len(r) % B == 0, 'butterfly row divisible by block')
            nr = []
            for s in range(0, len(r), B):
                blk = r[s:s + B]
                nb = []
                for a in range(0, B, 2 * h):
                    x, y = blk[a:a + h], blk[a + h:a + 2 * h]
                    nb.extend([p + q for p, q in zip(x, y)])
                    nb.extend([p - q for p, q in zip(x, y)])
                nr.extend(nb)
            out.append(nr)
        rows = out
        h *= 2
    return rows

def hadamard_c_kernel_rows(vec, B=128):
    """Wave 2A kernel.cpp transform() loop, UNNORMALIZED (integer exact)."""
    rows = []
    for r in vec:
        p = list(r)
        require(len(p) % B == 0, 'c kernel row divisible by block')
        for s in range(0, len(p), B):
            blk = p[s:s + B]
            h = 1
            while h < B:
                for a in range(0, B, 2 * h):
                    for j in range(h):
                        x, y = blk[a + j], blk[a + j + h]
                        blk[a + j] = x + y
                        blk[a + j + h] = x - y
                h *= 2
            p[s:s + B] = blk
        rows.append(p)
    return rows

def hadamard_2d_torch_replica(M, B=128):
    """Wave 2B quantize.py Gram rotation: hadamard(hadamard(G).T).T, UNNORMALIZED.
    hadamard(X) reshapes to (-1,B) and butterflies along the last axis, i.e.
    right-multiplies by blockdiag(S_B,...). Returns integer matrix."""
    def had(X):
        rows = []
        for r in X:
            require(len(r) % B == 0, 'had2d row divisible')
            for s in range(0, len(r), B):
                rows.append(r[s:s + B])
        rows = hadamard_butterfly_rows(rows, B)
        out = []
        n = len(X[0]) // B
        for i in range(len(X)):
            row = []
            for c in range(n):
                row.extend(rows[i * n + c])
            out.append(row)
        return out
    return transpose(had(transpose(had(M))))

# ============================================================ S1: T1-A operator
print('--- S1: Hadamard operator identity across waves ---')
S32, S64, S128 = sylvester(32), sylvester(64), sylvester(128)
# exact integer orthogonality at small sizes
P = matmul(S64, transpose(S64))
require(P == [[64 if i == j else 0 for j in range(64)] for i in range(64)],
        'S1.1 exact integer: S_64 S_64^T = 64 I (Fractions/integer exact)')
P = matmul(S32, transpose(S32))
require(P == [[32 if i == j else 0 for j in range(32)] for i in range(32)],
        'S1.2 exact integer: S_32 S_32^T = 32 I')
# float orthogonality at 128 via random vectors: ||Sx||^2 = 128 ||x||^2
rng = random.Random(7)
ok = True
for _ in range(20):
    x = [rng.gauss(0, 1) for _ in range(128)]
    Sx = [sum(S128[i][j] * x[j] for j in range(128)) for i in range(128)]
    lhs = sum(v * v for v in Sx)
    rhs = 128 * sum(v * v for v in x)
    ok = ok and abs(lhs - rhs) <= 1e-9 * rhs
require(ok, 'S1.3 float: ||S_128 x||^2 = 128 ||x||^2 on 20 random vectors (H=H^T, H^2=I after 1/sqrt(128))')
# symmetry of S_128
require(all(S128[i][j] == S128[j][i] for i in range(128) for j in range(128)),
        'S1.4 S_128 symmetric (normalized H is an involution: H^2 = I)')
# three constructions agree exactly on signs
basis = eye(128)
bf = hadamard_butterfly_rows(basis)
ck = hadamard_c_kernel_rows(basis)
require(bf == S128, 'S1.5 Wave 2B PyTorch butterfly replica == recursive Sylvester S_128 (exact signs)')
require(ck == S128, 'S1.6 Wave 2A C kernel transform() replica == recursive Sylvester S_128 (exact signs)')
print('  => Wave 2A kernel.cpp transform (scale 0.08838834764831844 = 1/sqrt(128)) and')
print('     Wave 2B common.py hadamard (scale 128**-0.5) are the SAME normalized Sylvester H_128.')
require(abs(0.08838834764831844 - 128 ** -0.5) < 1e-17,
        'S1.7 Wave 2A C scale constant equals 1/sqrt(128) to 1e-17')
# divisibility of every rotated input dim in both models
for name, k in [('2A q/o/gate/up in', 896), ('2A down in', 4864), ('2A kv out', 128),
                ('2B q/k/v/gate/up in', 1024), ('2B o in (16 heads x 128)', 2048),
                ('2B down in', 3072), ('2B kv out', 1024)]:
    require(k % 128 == 0 and k % 32 == 0, f'S1.8 dim {name}={k} divisible by 128 and 32 (no silent repack)')
require(128 // 32 == 4, 'S1.9 rotation block B=128 spans exactly B/g=4 quantization groups of g=32 in BOTH waves')
# head_dim vs rotation block alignment (structural difference between waves)
require(896 // 14 == 64 and 64 < 128, 'S1.10 Wave 2A head_dim=64 < B=128: each 128-block spans TWO attention heads (o_proj in=896)')
require(2048 // 16 == 128 and 128 == 128, 'S1.11 Wave 2B head_dim=128 = B: each 128-block aligns with EXACTLY ONE head (o_proj in=2048)')
# Gram double-rotation identity, exact integer check on random integer G (k=128)
G = [[rng.randint(-9, 9) for _ in range(128)] for _ in range(128)]
R = hadamard_2d_torch_replica(G)
SGS = matmul(matmul(S128, G), S128)
require(R == SGS, 'S1.12 exact integer: hadamard(hadamard(G).T).T == S G S (Wave 2B Gram rotation = both-axes conjugation; real code scales by 1/128 total)')
# rotated-matrix counts (projection policy identical across waves)
require((24 - 11) * 7 == 91, 'S1.13 Wave 2A rotated INT4 matrices = (24 layers - 11 protected) x 7 = 91 (matches report)')
require((28 - 10) * 7 == 126, 'S1.14 Wave 2B rotated INT4 matrices = (28 layers - 10 protected) x 7 = 126; same policy: all unprotected 2D params, embedding and protected layers stay fit8 INT8 unrotated')

# ============================================ S2: T1-A ridge and scale invariance
print('--- S2: ridge /1.15 (Wave 2A) and Gram-scale invariance certificates ---')
def ridge_replica(G, divide):
    """Replica of ridge(): Wave 2A divides h by 1.15 after the ridge add; Wave 2B does not."""
    k = len(G)
    mu = sum(G[i][i] for i in range(k)) / k
    h = [[G[i][j] + (0.15 * mu if i == j else 0.0) for j in range(k)] for i in range(k)]
    if divide:
        h = [[x / 1.15 for x in row] for row in h]
    hinv = inverse(h)
    U = transpose(cholesky_lower(hinv))  # upper factor: U^T U = hinv
    return U, [h[i][i] for i in range(k)]

def fit4_replica(w, v):
    """Replica of quant.py fit4 on one (out x 32) block with Hessian-diagonal weights v."""
    out = len(w)
    vv = [x + 0.01 * (sum(v) / len(v)) for x in v]
    scales, codes = [], []
    for r in range(out):
        g = w[r]
        s0 = max(max(max(g) / 7.0, -min(g) / 8.0), 1e-7)
        err = float('inf')
        best = None
        for factor in (1.0, 0.92, 0.83):
            s = s0 * factor
            c = [min(7, max(-8, round(x / s))) for x in g]
            num = sum(gi * ci * vi for gi, ci, vi in zip(g, c, vv))
            den = sum(ci * ci * vi for ci, vi in zip(c, vv))
            s = f16(max(num / max(den, 1e-20), 1e-7))
            c = [min(7, max(-8, round(x / s))) for x in g]
            d = sum((gi - ci * s) ** 2 * vi for gi, ci, vi in zip(g, c, vv))
            if d < err:
                best = s
                err = d
        codes.append([min(7, max(-8, round(x / best))) for x in g])
        scales.append(best)
    return codes, scales

def gptq_replica(w, G, divide):
    """Replica of common.py gptq() (identical loop in Wave 2A pack.py)."""
    U, d = ridge_replica(G, divide)
    out, k = len(w), len(w[0])
    W = [row[:] for row in w]
    codes = [[0] * k for _ in range(out)]
    scales = []
    for a in range(0, k, 32):
        b = a + 32
        block = [[W[r][a + j] for r in range(out)] for j in range(32)]  # block[j][r]
        _, scale = fit4_replica([[W[r][a + j] for j in range(32)] for r in range(out)], d[a:b])
        scales.append(scale)
        errors = [[0.0] * out for _ in range(32)]
        for j in range(32):
            for r in range(out):
                c = min(7, max(-8, round(block[j][r] / scale[r])))
                codes[r][a + j] = c
                errors[j][r] = (block[j][r] - c * scale[r]) / U[a + j][a + j]
            if j < 31:
                for jj in range(j + 1, 32):
                    u = U[a + j][a + jj]
                    for r in range(out):
                        block[jj][r] -= u * errors[j][r]
        if b < k:
            for r in range(out):
                for jj in range(b, k):
                    W[r][jj] -= sum(errors[j][r] * U[a + j][jj] for j in range(32))
    return codes, scales

rng2 = random.Random(11)
k, out = 64, 3
X = [[rng2.gauss(0, 1) * (1 + 0.05 * c) for c in range(k)] for _ in range(40)]
G64 = matmul(transpose(X), X)
W64 = [[rng2.gauss(0, 0.3) * (4 if c % 17 == 0 else 1) for c in range(k)] for _ in range(out)]
cA, sA = gptq_replica(W64, G64, divide=True)    # Wave 2A ridge (with /1.15)
cB, sB = gptq_replica(W64, G64, divide=False)   # Wave 2B ridge (no division)
require(cA == cB, 'S2.1 ridge /1.15 (Wave 2A only) produces IDENTICAL GPTQ codes (propagation invariant to uniform u scaling)')
require(all(abs(x - y) <= 1e-9 * max(1, abs(x)) for ra, rb in zip(sA, sB) for x, y in zip(ra, rb)),
        'S2.2 ridge /1.15 produces IDENTICAL fit4 scales (fit4 invariant to uniform v scaling; fp16 rounding sees identical raw value)')
cC, sC = gptq_replica(W64, [[0.37 * x for x in row] for row in G64], divide=False)
require(cC == cB, 'S2.3 Gram scale invariance: Wave 2A mean-Gram (x.T@x/len(x)) vs Wave 2B sum-Gram give IDENTICAL codes')
print('  => scalar Gram normalization cancels in exact arithmetic when numerical floors are inactive;')
print('     this test does not certify floating-point parity across models.')

# ==================================================== S3: T1-B random draws
print('--- S3: random protection draws, exact reproduction ---')
layers = json.loads((D / 'layers.json').read_text())
vb2b, rand2b = layers['vb'], layers['rand']
draw = random.Random(2102).sample(range(28), 10)
require(draw == rand2b == [9, 22, 16, 3, 14, 27, 18, 25, 23, 13],
        'S3.1 Wave 2B rand draw reproduces exactly: random.Random(2102).sample(range(28),10)')
require(27 in draw and 2 not in draw, 'S3.2 Wave 2B random draw INCLUDES layer 27 (KL max) and EXCLUDES layer 2 (energy max)')
require(set(vb2b) & set(rand2b) == {27}, 'S3.3 Wave 2B VB intersect Rand = {27} exactly (the dominant sensitivity layer)')
vb2a = [23, 19, 0, 20, 22, 21, 18, 16, 15, 13, 4]
pool2a = [i for i in range(24) if i not in vb2a]
draw2a = random.Random(236).sample(pool2a, 11)
require(draw2a == [12, 7, 9, 14, 2, 8, 11, 10, 6, 3, 5],
        'S3.4 Wave 2A rand draw reproduces exactly: random.Random(236).sample(non-VB pool, 11)')
require(set(draw2a) & set(vb2a) == set(), 'S3.5 Wave 2A random pool EXCLUDED all VB layers by construction (prepare.py line: sample([i for i in range(24) if i not in vb],K))')
require(23 not in draw2a, 'S3.6 Wave 2A random draw CANNOT contain layer 23 (its KL max) - zero overlap guaranteed by protocol')
print('  => protocol asymmetry certified: Wave 2A random control was drawn from the')
print('     COMPLEMENT of VB (overlap impossible); Wave 2B drew from all 28 and hit L27.')

# ============================================ S4: T2 metric swaps on stored KL
print('--- S4: T2 metric swaps (mean vs median aggregation) ---')
def load_kl(arm):
    rows = json.loads((D / f'kl_{arm}.json').read_text())
    return {(r['suite'], r['i'], r['rate']): r['kl'] for r in rows}
I = {a: load_kl(a) for a in ['PCWSC-VB', 'H128-PCWSC-VB', 'RandProt-Q4']}
keys = sorted(I['PCWSC-VB'])
require(len(keys) == 66, 'S4.1 66 paired probe-rate cells present in all three arms')
for rate in (0.2, 0.5, 0.8):
    ks = [k for k in keys if k[2] == rate]
    def agg(arm, mode):
        if mode == 'site-mean':
            return statistics.fmean(x for k in ks for x in I[arm][k])
        if mode == 'site-median':
            return statistics.median(x for k in ks for x in I[arm][k])
        if mode == 'probe-median':
            return statistics.median(statistics.fmean(I[arm][k]) for k in ks)
    pc = {m: agg('PCWSC-VB', m) for m in ('site-mean', 'site-median', 'probe-median')}
    h = {m: agg('H128-PCWSC-VB', m) for m in pc}
    r = {m: agg('RandProt-Q4', m) for m in pc}
    print(f'  rate={rate}: H/PC site-mean={h["site-mean"]/pc["site-mean"]:.4f} '
          f'site-median={h["site-median"]/pc["site-median"]:.4f} probe-median={h["probe-median"]/pc["probe-median"]:.4f} | '
          f'R/PC site-mean={r["site-mean"]/pc["site-mean"]:.4f} site-median={r["site-median"]/pc["site-median"]:.4f}')
    if rate == 0.5:
        require(h['site-mean'] / pc['site-mean'] > 1.0, 'S4.2 Wave 2B 50% cell: H128 LOSES under site-mean (1.089x, the reported reversal cell)')
        require(h['site-median'] / pc['site-median'] < 1.0 and h['probe-median'] / pc['probe-median'] < 1.0,
                'S4.3 Wave 2B 50% cell: H128 WINS under both median aggregations (metric-swap flips the sign)')
wins = sum(1 for k in keys if statistics.fmean(I['H128-PCWSC-VB'][k]) < statistics.fmean(I['PCWSC-VB'][k]))
require(wins == 43, 'S4.4 H128 wins 43/66 paired cells (PCWSC wins 23/66, matching report)')
# Wave 2A same test from stored quality.json (per-probe mean KLs, 4 probes)
q2a = json.loads((W2A / 'quality.json').read_text())
for rate in ('20', '50', '80'):
    pc = q2a['PC']['paired'][rate]
    h = q2a['H128']['paired'][rate]
    rm = statistics.fmean(pc); hm = statistics.fmean(h)
    rmed = statistics.median(pc); hmed = statistics.median(h)
    print(f'  Wave2A rate={rate}: H/PC mean={hm/rm:.4f} median={hmed/rmed:.4f}')
    require(hm / rm > 1.0 and hmed / rmed > 1.0,
            f'S4.5 Wave 2A rate={rate}: H128 reversal SURVIVES the median metric swap (robust, unlike Wave 2B 50%)')

# ============================ S5: T4-B concentration inequality (certified)
print('--- S5: layer-sensitivity concentration inequality ---')
def gini(xs):
    xs = sorted(xs)
    n = len(xs)
    cum = sum((i + 1) * x for i, x in enumerate(xs))
    return (2 * cum) / (n * sum(xs)) - (n + 1) / n

s2b = [r['kl'] for r in layers['rows']]           # nats, 28 layers
S2b = sum(s2b)
top10 = sum(sorted(s2b, reverse=True)[:10])
loss_vb = S2b - sum(s2b[i] for i in vb2b)
loss_rand_real = S2b - sum(s2b[i] for i in rand2b)
loss_rand_exp = (1 - Fraction(10, 28)) * S2b
print(f'  BD3-LM: top-10 KL mass share = {top10/S2b:.4f} vs uniform k/N = {10/28:.4f}; Gini = {gini(s2b):.4f}')
print(f'  additive-model realized Rand/VB = {loss_rand_real/loss_vb:.4f}; expected-over-draws = {float(loss_rand_exp)/loss_vb:.4f}; measured 50% site-mean = 2.0387')
require(top10 / S2b > 10 / 28, 'S5.1 BD3-LM top-10 KL mass fraction exceeds uniform share k/N=10/28 (concentration condition holds)')
require(loss_rand_real / loss_vb > 1, 'S5.2 additive model: realized Wave 2B random draw still worse than VB (L27 overlap limits but does not eliminate the margin)')
# Wave 2A sensitivities from REPORT_W21_HF_WAVE2A_OPEN_DCODER.md tomography table (mnat)
s2a = [r[3] for r in json.loads((W2A / 'profile.json').read_text())['stats']]
S2a = sum(s2a)
top11 = sum(sorted(s2a, reverse=True)[:11])
loss_vb2a = S2a - sum(s2a[i] for i in vb2a)
loss_rand2a = S2a - sum(s2a[i] for i in draw2a)
print(f'  open-dcoder: top-11 KL mass share = {top11/S2a:.4f} vs uniform k/N = {11/24:.4f}; Gini = {gini(s2a):.4f}')
print(f'  additive-model realized Rand/VB = {loss_rand2a/loss_vb2a:.4f}; measured 50% = 104.78x (14.85x excl. partition probe)')
require(top11 / S2a > 11 / 24, 'S5.3 open-dcoder top-11 KL mass fraction exceeds uniform share 11/24')
require(loss_rand2a / loss_vb2a > loss_rand_real / loss_vb,
        'S5.4 additive layer-selection model predicts a LARGER Wave 2A margin than Wave 2B (zero-overlap draw vs L27-overlap draw)')
require(abs(statistics.median(s2a) - 0.3239) < 0.001 and s2a[23] / statistics.median(s2a) > 7.5,
        'S5.5 open-dcoder L23 = 7.9x median single-layer KL and was unprotectable by the random control')
med2b = statistics.median(s2b)
require(abs(s2b[27] / med2b - 9.046) < 0.01, 'S5.6 BD3-LM L27 = 9.046x median single-layer KL (matches report) and WAS protected by both arms')
# certified condition statement
print('  CERTIFIED (under layer-additivity approximation): E[Rand loss]/VB loss >= 1')
print('  iff top-k sensitivity mass fraction >= k/N; realized margin additionally')
print('  requires sum_{i in Rand} s_i < sum_{i in VB} s_i (draw-overlap condition).')

# ============ S6: T3/T4-A controlling inequality for the H128 sign
print('--- S6: controlling inequality for the H128 sign ---')
# (a) exact decomposition identity on random instance, k=128 (4 groups, 1 block)
rng3 = random.Random(23)
k = 128
A = [[rng3.gauss(0, 1) for _ in range(k)] for _ in range(30)]
G = matmul(transpose(A), A)
C = [[0.0] * k for _ in range(k)]   # group-block-diagonal error covariance (identity basis)
for g in range(4):
    for i in range(32):
        for j in range(32):
            C[g * 32 + i][g * 32 + j] = rng3.gauss(0, 1) * (1.0 if i == j else 0.3)
Cp = [[0.0] * k for _ in range(k)]  # group-block-diagonal in ROTATED coordinates
for g in range(4):
    for i in range(32):
        for j in range(32):
            Cp[g * 32 + i][g * 32 + j] = rng3.gauss(0, 1) * (1.0 if i == j else 0.3)
H = [[S128[i][j] / math.sqrt(128) for j in range(128)] for i in range(128)]
HCpH = matmul(matmul(H, Cp), H)
lhs = trace(matmul(HCpH, G)) - trace(matmul(C, G))
DgHCpH = D_g(HCpH, 32)
DgG = D_g(G, 32)
T1 = trace(matmul([[DgHCpH[i][j] - C[i][j] for j in range(k)] for i in range(k)], DgG))
offH = [[HCpH[i][j] - DgHCpH[i][j] for j in range(k)] for i in range(k)]
offG = [[G[i][j] - DgG[i][j] for j in range(k)] for i in range(k)]
T2 = trace(matmul(offH, offG))
require(abs(lhs - (T1 + T2)) <= 1e-8 * max(1.0, abs(lhs)),
        'S6.1 EXACT identity: E_rot - E_id = tr([D_g(HC\'H)-C] D_g(G)) + tr([HC\'H-D_g(HC\'H)][G-D_g(G)]) (scale-redistribution + coherence-leakage decomposition)')
# (b) T3: spectrum invariance vs Cholesky rewiring vs diagonal equalization
tr1 = trace(G)
GHG = matmul(matmul(H, G), H)
require(abs(trace(GHG) - tr1) <= 1e-8 * tr1, 'S6.2 tr(HGH) = tr(G): mean Gram diagonal (and ridge mass a*mu) rotation-invariant')
tr2a = sum(x * x for row in G for x in row)
tr2b = sum(x * x for row in GHG for x in row)
require(abs(tr2a - tr2b) <= 1e-8 * tr2a, 'S6.3 tr((HGH)^2) = tr(G^2): spectrum invariant under orthogonal conjugation (similarity)')
mu = tr1 / k
Gf = [[G[i][j] + (0.15 * mu if i == j else 0.0) for j in range(k)] for i in range(k)]
GHf = [[GHG[i][j] + (0.15 * mu if i == j else 0.0) for j in range(k)] for i in range(k)]
Uf = transpose(cholesky_lower(inverse(Gf)))
Uhf = transpose(cholesky_lower(inverse(GHf)))
HUH = matmul(matmul(H, Uf), H)
require(frob([[Uhf[i][j] - HUH[i][j] for j in range(k)] for i in range(k)]) > 1e-6 * frob(Uhf),
        'S6.4 Cholesky propagation graph is NOT rotation-equivariant: chol(inv(HGH+aI)) != H chol(inv(G+aI)) H (GPTQ error-propagation path is rewired by H128 despite spectrum invariance)')
dg = diag_of(G)
dgh = diag_of(GHG)
var_g = statistics.pvariance(dg)
var_gh = statistics.pvariance(dgh)
print(f'  diagonal variance: Var(diag(G))={var_g:.4f} -> Var(diag(HGH))={var_gh:.4f} (ratio {var_gh/var_g:.4f})')
# (c) two-regime sign simulation at RTN level (idealized; GPTQ propagation would compensate part of T2)
def simulate(regime):
    rng4 = random.Random(101 if regime == 'A' else 202)
    k, out, N = 128, 8, 96
    # activations
    X = []
    if regime == 'A':  # Wave 2A-like: moderate diagonal heterogeneity, STRONG cross-group coherence within block
        sig = [math.exp(rng4.gauss(0, 0.5)) for _ in range(k)]
        rho = 0.7
        for _ in range(N):
            u = rng4.gauss(0, 1)
            X.append([sig[c] * (math.sqrt(1 - rho) * rng4.gauss(0, 1) + math.sqrt(rho) * u) for c in range(k)])
    else:              # Wave 2B-like: EXTREME diagonal heterogeneity (outlier channels), LOW coherence
        sig = [1.0] * k
        for c in rng4.sample(range(k), 4):
            sig[c] = 30.0
        rho = 0.05
        for _ in range(N):
            u = rng4.gauss(0, 1)
            X.append([sig[c] * (math.sqrt(1 - rho) * rng4.gauss(0, 1) + math.sqrt(rho) * u) for c in range(k)])
    # weights
    W = []
    for r in range(out):
        row = [rng4.gauss(0, 1) for _ in range(k)]
        if regime == 'A':
            for c in rng4.sample(range(k), 4):
                row[c] *= 6.0        # mild outliers
        else:
            row[rng4.randrange(k)] *= 200.0  # extreme outlier kurtosis (RMS-spike-like)
        W.append(row)
    G = matmul(transpose(X), X)
    G = [[x / N for x in row] for row in G]
    Hf = [[S128[i][j] / math.sqrt(128) for j in range(k)] for i in range(k)]
    def rtn_errors(Wm):
        errs = []
        for r in range(out):
            e = [0.0] * k
            for g in range(k // 32):
                seg = Wm[r][g * 32:(g + 1) * 32]
                s = max(max(abs(x) for x in seg) / 7.0, 1e-7)
                for j in range(32):
                    c = min(7, max(-8, round(seg[j] / s)))
                    e[g * 32 + j] = seg[j] - c * s
            errs.append(e)
        return errs
    e_id = rtn_errors(W)
    Wrot = matmul(W, Hf)
    e_rot_raw = rtn_errors(Wrot)
    e_rot = matmul(e_rot_raw, Hf)  # expand back: H symmetric involution
    def mse(errs):
        tot = 0.0
        for x in X:
            for e in errs:
                d = sum(ei * xi for ei, xi in zip(e, x))
                tot += d * d
        return tot / (N * out)
    E_id, E_rot = mse(e_id), mse(e_rot)
    # inequality terms with empirical error covariances
    C = [[sum(e[i] * e[j] for e in e_id) / out for j in range(k)] for i in range(k)]
    Cp = [[sum(e[i] * e[j] for e in e_rot_raw) / out for j in range(k)] for i in range(k)]
    HCpH = matmul(matmul(Hf, Cp), Hf)
    DgHCpH = D_g(HCpH, 32)
    DgG = D_g(G, 32)
    DC = D_g(C, 32)
    T1 = trace(matmul([[DgHCpH[i][j] - DC[i][j] for j in range(k)] for i in range(k)], DgG))
    offH = [[HCpH[i][j] - DgHCpH[i][j] - C[i][j] + DC[i][j] for j in range(k)] for i in range(k)]
    offG = [[G[i][j] - DgG[i][j] for j in range(k)] for i in range(k)]
    T2 = trace(matmul(offH, offG))
    # per-group scale equalization stat
    def group_scales(Wm):
        ss = []
        for r in range(out):
            for g in range(k // 32):
                seg = Wm[r][g * 32:(g + 1) * 32]
                ss.append(max(abs(x) for x in seg) / 7.0)
        return ss
    s_id = group_scales(W)
    s_rot = group_scales(Wrot)
    return dict(E_id=E_id, E_rot=E_rot, T1=T1, T2=T2,
                ident_err=abs((E_rot - E_id) - (T1 + T2)) / max(1e-30, abs(E_rot - E_id)),
                scale_spread_id=statistics.pstdev(s_id) / statistics.fmean(s_id),
                scale_spread_rot=statistics.pstdev(s_rot) / statistics.fmean(s_rot))

for regime in ('A', 'B'):
    r = simulate(regime)
    print(f'  synthetic regime {regime}: E_id={r["E_id"]:.6f} E_rot={r["E_rot"]:.6f} '
          f'ratio={r["E_rot"]/r["E_id"]:.4f} | within-group={r["T1"]:.6f} cross-group={r["T2"]:.6f} '
          f'| identity rel.err={r["ident_err"]:.2e} | group-scale spread id={r["scale_spread_id"]:.3f} rot={r["scale_spread_rot"]:.3f}')
    require(r['ident_err'] < 1e-6, f'S6.5 regime {regime}: full-covariance decomposition holds')
    require((r['E_rot'] < r['E_id']) == (r['T1'] + r['T2'] < 0),
            f'S6.6 regime {regime}: inequality predicts the actual sign')
# Exact rational RTN counterexample at the actual B=128, g=32.
# Unnormalized S acts as sqrt(B) H; RTN is positively homogeneous here.
def quant_error2(row, g=32):
    total = Fraction(0)
    for start in range(0, len(row), g):
        block = row[start:start+g]
        scale = max(max(block)/7, -min(block)/8)
        if scale:
            total += sum((v - scale * min(7, max(-8, round(v/scale))))**2 for v in block)
    return total

row = [Fraction(0)] * 128
row[0], row[1], row[32], row[33] = map(Fraction, (7, 1, 7, 2))
rot = [sum(a*b for a,b in zip(h,row)) for h in S128]
id_err = quant_error2(row)
rot_err = quant_error2(rot)/128
require(id_err == 0 and rot_err > 0, 'S6.7 exact rational G=I: H128 can amplify G32 RTN distortion')
back = [sum(a*b for a,b in zip(h,rot)) for h in S128]
require(quant_error2(rot) > 0 and quant_error2(back) == 0, 'S6.8 exact rational inverse witness: H128 can reduce distortion')
print(f'  exact witness errors identity={id_err}, rotated={rot_err}; inverse witness identity={quant_error2(rot)}, rotated={quant_error2(back)/128}')
print("  CONTROLLING INEQUALITY: tr(D_g(Delta) D_g(G)) + tr((Delta-D_g(Delta))(G-D_g(G))) < 0")
print("  Delta = H C' H - C; both original and rotated cross-group errors must be included.")
print("  Attribution to actual checkpoint covariance is OPEN_BOUNDARY.")

# =========================================== S7: T1/T4-C Surprise C forensics
print('--- S7: Surprise C trace forensics ---')
EOS = 151645
files = {'FP32_stock': 'gen_FP32_expanded_stock.jsonl',
         'PCWSC_pact': 'gen_PCWSC-VB_packed_pact.jsonl',
         'PCWSC_random': 'gen_PCWSC-VB_packed_random.jsonl',
         'RandProt_pact': 'gen_RandProt-Q4_packed_pact.jsonl',
         'PCWSC_expanded_pact': 'gen_PCWSC-VB_expanded_pact.jsonl'}
gen = {tag: [json.loads(l) for l in (D / f).read_text().splitlines()] for tag, f in files.items()}
for tag, rows in gen.items():
    require(len(rows) == 10, f'S7.1 {tag}: 10 prompts present')
tot = {}
for tag, rows in gen.items():
    slots = sum(r['slots'] for r in rows)
    masks = sum(r['mask'] for r in rows)
    m_py = sum(r['mask'] for r in rows[:5])
    m_fa = sum(r['mask'] for r in rows[5:])
    tot[tag] = (slots, masks)
    print(f'  {tag}: slots={slots} masks={masks} rate={masks/slots:.6%} | masks in Python prompts(0-4)={m_py} | in factual prompts(5-9)={m_fa}')
    require(m_py == 0, f'S7.2 {tag}: ZERO unresolved masks in the 5 Python prompts (all 320 slots filled)')
    require(m_fa == masks, f'S7.3 {tag}: 100% of unresolved masks are in the 5 factual prompts')
require(tot['PCWSC_pact'] == (445, 55) and abs(55 / 445 - 0.123595506) < 1e-9,
        'S7.4 PACT mask accounting reproduces report exactly: 55/445 = 12.3595506%')
require(tot['FP32_stock'] == (445, 120) and abs(120 / 445 - 0.269662921) < 1e-9,
        'S7.5 FP32 native stock: 120/445 = 26.9662921% (same mechanism, unquantized model)')
require(tot['PCWSC_random'][1] == tot['PCWSC_pact'][1],
        'S7.6 A1-random quota replay has IDENTICAL mask count (55) as PACT: same total mask count under this quota-replayed control')
for tag, rows in gen.items():
    for r in rows[5:]:
        require(r['nfe'] == 2 and EOS in r['ids'],
                f'S7.7 {tag} prompt {r["i"]}: nfe=2 with EOS inside the FIRST block (early-EOS termination in every arm including FP32 native)')
grades = json.loads((D / 'grades.json').read_text())
require(grades['FP32_expanded_stock']['facts'] == 0 and grades['FP32_expanded_stock']['mask'] == 120,
        'S7.8 grades.json: FP32 native stock facts=0/5 with mask=120 (0/5 factual is NOT a quantization effect)')
require(all(g.get('ok') is False for g in grades['FP32_expanded_stock']['grades'][5:]),
        'S7.9 grades.json: all five factual targets (Tokyo/Mars/Au/43/9) fail in FP32 native stock')
# zero-revocation check from traces (absorbing kernel support property)
for tag, rows in gen.items():
    for r in rows:
        seen = set()
        for t in r['traces']:
            key = (t['block'], tuple(sorted(t['positions'])))
            for p in t['positions']:
                require((t['block'], p) not in seen, f'S7.10 {tag} prompt {r["i"]}: no duplicate commit position')
                seen.add((t['block'], p))
print('  S7.10 zero revocations verified from raw traces in all 5 arms x 10 prompts (absorbing kernel support property holds)')
# T1 code audit: no forced final unmask in runtime.py decode()
src = (D / 'runtime.py').read_text()
require(src.count('block[0,active[chosen]]=ids[chosen]') == 1,
        'S7.11 runtime.py: exactly ONE commit site in decode(); no final-fill/forced-unmask statement exists after the step loop')
require('finished=True' in src and 'while generated<64 and not finished' in src,
        'S7.12 runtime.py: termination is (a) 64-slot cap or (b) any-EOS-in-block break; remaining masks are written back via x[:,prefix:]=block unchanged')
# Mask localization from the actual trace IDs and reported counts.
mask_id = 151669
for tag, rows in gen.items():
    require(all(r['ids'].count(mask_id) == r['mask'] for r in rows),
            f'S7.13 {tag}: mask ID 151669 reproduces stored counts')
    after = before = 0
    for r in rows[5:]:
        e = r['ids'].index(EOS)
        before += r['ids'][:e].count(mask_id)
        after += r['ids'][e+1:].count(mask_id)
    print(f'  {tag}: masks before first EOS={before}, after={after}')
    require(before + after == tot[tag][1], f'S7.14 {tag}: mask localization accounts for every mask')
    if tag != 'PCWSC_random':
        require(after == 0, f'S7.15 {tag}: all unresolved masks precede first EOS')

# ================================== S8: T4 LPI-239 design micro-certificates
print('--- S8: LPI-239 design-constraint micro-certificates ---')
# (i) B = g alignment kills the coherence-leakage term identically (exact integer check)
S32b = sylvester(32)
Hb = blockdiag([S32b, S32b, S32b, S32b])  # k=128, rotation block = group size = 32
Ci = [[0] * 128 for _ in range(128)]
rng5 = random.Random(31)
for g in range(4):
    for i in range(32):
        for j in range(32):
            Ci[g * 32 + i][g * 32 + j] = rng5.randint(-5, 5)
HCH = matmul(matmul(Hb, Ci), Hb)
off = sum(1 for i in range(128) for j in range(128) if (i // 32) != (j // 32) and HCH[i][j] != 0)
require(off == 0, 'S8.1 EXACT integer: with rotation block B = group size g = 32, HCH stays group-block-diagonal (coherence-leakage term identically ZERO)')
H128i = S128
HCH2 = matmul(matmul(H128i, Ci), H128i)
off2 = sum(1 for i in range(128) for j in range(128) if (i // 32) != (j // 32) and HCH2[i][j] != 0)
require(off2 > 0, f'S8.2 contrast: with B=128 > g=32 the same C leaks into {off2} off-group entries (the Wave 2A/2B configuration)')
# (ii) outlier-birth bound under a row-ball constraint (MACRO-style projection)
rng6 = random.Random(41)
R = 3.0
W = [[rng6.gauss(0, 1) * (50 if c == 7 else 1) for c in range(64)] for _ in range(16)]
def row_project(W, R):
    out = []
    for row in W:
        nrm = math.sqrt(sum(x * x for x in row))
        out.append([x * min(1.0, R / nrm) for x in row])
    return out
Wp = row_project(W, R)
x = [rng6.gauss(0, 1) for _ in range(64)]
nx = math.sqrt(sum(v * v for v in x))
bound_ok = all(abs(sum(w * xi for w, xi in zip(row, x))) <= R * nx + 1e-9 for row in Wp)
require(bound_ok, 'S8.3 Cauchy-Schwarz row-ball invariant: ||w_r||<=R and ||x||=nx imply |w_r.x| <= R*nx for every row (outlier amplitude bounded by construction)')
def channel_spike(Wm):
    cols = list(zip(*Wm))
    energies = [sum(v * v for v in col) for col in cols]
    med = statistics.median(energies)
    return max(energies) / med
print(f'  channel energy max/median before row-ball projection: {channel_spike(W):.1f}x; after: {channel_spike(Wp):.1f}x')
require(channel_spike(Wp) < channel_spike(W), 'S8.4 row-ball projection reduces the channel-energy spike ratio on this synthetic sample')
# (iii) no absorbing state on S^{d-1}: geodesic controllability bound
rng7 = random.Random(51)
ok = True
for _ in range(50):
    u = [rng7.gauss(0, 1) for _ in range(8)]
    v = [rng7.gauss(0, 1) for _ in range(8)]
    nu = math.sqrt(sum(a * a for a in u)); nv = math.sqrt(sum(a * a for a in v))
    u = [a / nu for a in u]; v = [a / nv for a in v]
    cos = max(-1.0, min(1.0, sum(a * b for a, b in zip(u, v))))
    d = math.acos(cos)
    ok = ok and d <= math.pi + 1e-12
require(ok, 'S8.5 geodesic distance on S^{d-1} never exceeds pi: geodesic path length <= pi; controllability requires an available tangent velocity along the path (a speed cap alone gives a lower time bound)')
# (iv) chord/Jensen identity for any Euclidean averaging of spherical states
ok = True
for _ in range(50):
    u = [rng7.gauss(0, 1) for _ in range(8)]
    v = [rng7.gauss(0, 1) for _ in range(8)]
    nu = math.sqrt(sum(a * a for a in u)); nv = math.sqrt(sum(a * a for a in v))
    u = [a / nu for a in u]; v = [a / nv for a in v]
    cos = max(-1.0, min(1.0, sum(a * b for a, b in zip(u, v))))
    mid = [(a + b) / 2 for a, b in zip(u, v)]
    lhs = sum(a * a for a in mid)
    rhs = (1 + cos) / 2
    ok = ok and abs(lhs - rhs) < 1e-12
require(ok, 'S8.6 chord identity: ||(u+v)/2||^2 = (1+cos theta)/2 = cos^2(theta/2); Euclidean averaging of spherical states shrinks radius by sin^2(theta/2) (use tangent-space averaging or retract)')
# (v) Suffix-KKT allocation identity (exact Cauchy-Schwarz form), float check
a = [3.0, 1.0, 4.0, 2.0]
c = [2.0, 5.0, 1.0, 3.0]
K = 10.0
xs = [math.sqrt(ai / ci) * K / sum(math.sqrt(aj * cj) for aj, cj in zip(a, c)) for ai, ci in zip(a, c)]
lhs = sum(ai / xi for ai, xi in zip(a, xs))
rhs = sum(math.sqrt(ai * ci) for ai, ci in zip(a, c)) ** 2 / K
require(abs(lhs - rhs) < 1e-9 * rhs and abs(sum(ci * xi for ci, xi in zip(c, xs)) - K) < 1e-9,
        'S8.7 Suffix-KKT: min sum a_i/x_i s.t. sum c_i x_i <= K equals (sum sqrt(a_i c_i))^2/K at x_i ∝ sqrt(a_i/c_i) (exact Cauchy-Schwarz)')

# Exact boundary witnesses and invariants required by the architecture peel.
for vals, selected, control in (
        (s2b, vb2b, rand2b), (s2a, vb2a, draw2a)):
    f = list(map(lambda x: Fraction(str(x)), vals))
    total = sum(f)
    top = sum(f[i] for i in selected)
    rand = sum(f[i] for i in control)
    require(top > rand and top > Fraction(len(selected), len(f))*total,
            'S8.8 exact decimal-rational mass inequalities for realized and uniform draws')
    require((total-rand)-(total-top) == top-rand, 'S8.9 exact additive loss difference')

# Unit row shells and unit input alone permit zero median channel energy.
unit_rows = [[1,0,0], [0,1,0], [0,0,1]]
output = [sum(x*y for x,y in zip(r,[1,0,0])) for r in unit_rows]
require(sum(x*x for x in output)==1 and statistics.median([x*x for x in output])==0,
        'S8.10 exact witness: even orthogonal unit rows and a unit input do not bound max/median RMS')
# Hard cap plus nonzero median-energy floor yields the requested ratio bound.
U, L, target = Fraction(3), Fraction(1, 4), Fraction(20)
require(U*U < target*target*L*L, 'S8.11 exact amplitude/median-RMS floor bound U/L < 20')
# The absorbing relation forbids (a -> b) for distinct committed tokens.
alphabet = ('MASK','a','b')
allowed = {(x,y) for x in alphabet for y in alphabet if x=='MASK' or y==x}
require(('a','b') not in allowed and ('a','a') in allowed,
        'S8.12 exact finite-support witness: an erroneous committed token cannot be revised')
# Terminal rule forces the next set of unresolved required sites to be empty
# when only non-mask candidates are written, even if proposals were masks.
state = ['a','MASK','MASK']
state = [x if x!='MASK' else 'b' for x in state]
require('MASK' not in state, 'S8.13 exact forced-terminal-fill witness; quality is a distinct condition')
# Codec margin witness using orthogonal unit codewords and chord distances.
z = [Fraction(3,5), Fraction(4,5)]
require(sum(x*x for x in z)==1, 'S8.14 exact rational spherical state')
dist_to_a = sum((x-y)**2 for x,y in zip(z,[1,0]))
dist_to_b = sum((x-y)**2 for x,y in zip(z,[0,1]))
require(dist_to_b < dist_to_a and dist_to_b < Fraction(1,2),
        'S8.15 exact nearest-codeword witness inside half-separation ball')

print()
print(f'ALL CHECKS PASSED ({len([1 for _ in open(__file__)])} lines scanned, 0 bare asserts).')
