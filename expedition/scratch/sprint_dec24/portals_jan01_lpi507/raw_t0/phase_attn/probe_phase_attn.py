#!/usr/bin/env python3
"""
M3 Phase-1 Discovery (LPI-507) — exact sanity probe of the PhaseAttn attention operator.
Pure Python + fractions.Fraction (exact rational arithmetic) + math (float cross-checks).
Tests claims in jacksonjp0311-gif/phase-attn (Engine v1..v15):

  P1  RoPE unwind/rewind = exact orthogonal (norm-preserving) operator; partial-RoPE
      leaves NoPE dims bit-identical. (gauge.py: rope_unwind/rope_rewind)
  P2  "Exact NoPE Softmax-Invariant Mean Subtraction Theorem": adding a static per-channel
      mean mu to ALL NoPE keys leaves softmax(q·k_j) unchanged (constant logit shift cancels).
      Claimed on real Qwen4 tensors: out_cos=1.0, rel_l2=7.46e-07, attn_kl=1.54e-09.
  P3  Gemma 4 K=V fusion identity: QK-Norm + k_eq_v (wv=None) => k_nope = gamma_K ⊙ v_nope,
      so q·k_nope = (q ⊙ gamma_K)·v_nope; one 640-dim buffer [K_rope(128)|V_nope(384)|V_rope_src(128)]
      suffices (config: attention_k_eq_v=true, global_head_dim=512, partial_rotary_factor=0.25).
  P4  Randomized Hadamard RH exactly orthogonal: RH^T RH = I (norm preservation of pre-VQ mix).
  P5  H64 subset E8 claim: every row of 64x64 Sylvester Hadamard, split into 8 blocks of 8,
      has even negative-sign parity per block => each block is an exact E8 root of 2nd kind.
      Claimed 64/64 rows, alpha=1.0000.
  P6  E8 codebook geometry: 240 roots = 112 type-(±1/√2,±1/√2) + 128 type-(±1/√8)^8 even-parity.
  P7  MMSE attenuation law E[q^T k_hat] = (1-NMSE_K)(q^T k) for optimal scalar quantizer
      (Monte-Carlo, 4-level Gaussian Lloyd-Max = phase_q2 style).
  P8  Rank/expressivity vs RoPE: (a) RoPE logits depend only on (m-n) — exact check;
      (b) PhaseAttn gauge transform (mean-subtract + diag scale + orthogonal mix) is exactly
      invertible => zero expressivity/rank loss before quantization; position stored exactly
      as int32, only the position-independent residual is quantized.
  P9  Spectral/SNR: E8-256 lattice VQ (1.0 bpe) vs 1D 1-bit scalar on isotropic Gaussian —
      check claimed "+0.58 dB over 1D 1-bit" ordering (Monte-Carlo, fixed seed).
"""
import math, random
from fractions import Fraction as F

random.seed(20260401)
results = []
def record(name, ok, detail):
    results.append((name, bool(ok), detail))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}\n       {detail}")

def dot(a, b): return sum(x*y for x, y in zip(a, b))
def norm2(a): return dot(a, a)

def rope_apply(k, theta, t):
    half = len(k)//2
    c, s = math.cos(theta*t), math.sin(theta*t)
    re, im = k[:half], k[half:]
    return [r*c - i*s for r, i in zip(re, im)] + [i*c + r*s for r, i in zip(re, im)]

def rope_unapply(k, theta, t):
    half = len(k)//2
    c, s = math.cos(theta*t), math.sin(theta*t)
    re, im = k[:half], k[half:]
    return [r*c + i*s for r, i in zip(re, im)] + [i*c - r*s for r, i in zip(re, im)]

# ---------- P1 ----------
dim = 8
k = [random.gauss(0, 1) for _ in range(dim)]
theta, t = 0.37, 11
k_post = rope_apply(k, theta, t)
k_back = rope_unapply(k_post, theta, t)
err = max(abs(a-b) for a, b in zip(k, k_back))
record("P1a RoPE unwind(rewind(k)) == k", err < 1e-12, f"max|err|={err:.3e}")
record("P1b RoPE norm preservation", abs(norm2(k)-norm2(k_post)) < 1e-9,
       f"||pre||^2={norm2(k):.12f} ||post||^2={norm2(k_post):.12f}")
kp = [random.gauss(0, 1) for _ in range(8)]
rot = rope_apply(kp[:4], theta, t) + kp[4:]
back = rope_unapply(rot[:4], theta, t) + rot[4:]
nope_same = all(abs(a-b) < 1e-15 for a, b in zip(back[4:], kp[4:]))
record("P1c Partial-RoPE: NoPE dims bit-identical", nope_same and max(abs(a-b) for a, b in zip(back, kp)) < 1e-12,
       f"NoPE unchanged={nope_same}")

# ---------- P2 (exact rationals) ----------
T, d = 6, 4
q = [F(random.randint(-5, 5), random.randint(1, 4)) for _ in range(d)]
keys = [[F(random.randint(-5, 5), random.randint(1, 4)) for _ in range(d)] for _ in range(T)]
mu = [F(random.randint(-3, 3), random.randint(1, 3)) for _ in range(d)]
def softmax(logits):
    m = max(logits)
    exps = [math.exp(float(l - m)) for l in logits]
    Z = sum(exps)
    return [e/Z for e in exps]
l0 = [dot(q, kk) for kk in keys]
l1 = [dot(q, [kk[i]+mu[i] for i in range(d)]) for kk in keys]
shift = dot(q, mu)
const_shift = all(l1[j]-l0[j] == shift for j in range(T))
p0, p1 = softmax(l0), softmax(l1)
maxdp = max(abs(a-b) for a, b in zip(p0, p1))
record("P2 NoPE mean-shift softmax invariance (exact)", const_shift and maxdp < 1e-12,
       f"constant logit shift={const_shift} (shift={float(shift):.4f}); max|dSoftmax|={maxdp:.3e}")
vals = [[random.gauss(0, 1) for _ in range(d)] for _ in range(T)]
o0 = [sum(p0[j]*vals[j][i] for j in range(T)) for i in range(d)]
o1 = [sum(p1[j]*vals[j][i] for j in range(T)) for i in range(d)]
record("P2b attention output invariant under NoPE mean shift",
       max(abs(a-b) for a, b in zip(o0, o1)) < 1e-12,
       f"max|dOut|={max(abs(a-b) for a,b in zip(o0,o1)):.3e}")

# ---------- P3 ----------
d = 6
q_raw = [random.gauss(0, 1) for _ in range(d)]
gQ = [random.gauss(0.5, 0.2) for _ in range(d)]
gK = [random.gauss(0.5, 0.2) for _ in range(d)]
v_nope = [random.gauss(0, 1) for _ in range(d)]          # = k_raw because k_eq_v (wv=None)
q = [a*b for a, b in zip(gQ, q_raw)]
k_nope = [a*b for a, b in zip(gK, v_nope)]
lhs = dot(q, k_nope)
rhs = dot([a*b for a, b in zip(q, gK)], v_nope)
record("P3 Gemma4 K=V fusion q.k_nope == (q*gamma_K).v_nope", abs(lhs-rhs) < 1e-12,
       f"lhs={lhs:.12f} rhs={rhs:.12f} |d|={abs(lhs-rhs):.3e}")
rotary = int(512*0.25)
record("P3b buffer arithmetic 128+384+128=640", rotary == 128 and 512-rotary == 384 and rotary+(512-rotary)+128 == 640,
       f"rotary={rotary} nope={512-rotary} buffer={rotary+(512-rotary)+128}")

# ---------- P4: Randomized Hadamard orthogonality (exact, integer Sylvester) ----------
def sylvester(n):
    H = [[1]]
    while len(H) < n:
        H = [r+r for r in H] + [r+[-x for x in r] for r in H]
    return H
n = 8
H = sylvester(n)
signs = [1 if random.random() > 0.5 else -1 for _ in range(n)]
RH = [[signs[i]*H[i][j] for j in range(n)] for i in range(n)]   # signs[:,None]*H (row scaling)
# RH^T RH = n * I  (unnormalized); normalized RH/sqrt(n) is orthogonal
ok = True
for i in range(n):
    for j in range(n):
        v = sum(RH[r][i]*RH[r][j] for r in range(n))
        expect = n if i == j else 0
        if v != expect: ok = False
record("P4 Randomized Hadamard RH^T RH = n*I (exact integer)", ok,
       f"checked {n}x{n} Sylvester+signs, all entries exact")
# norm preservation of the mix on a random vector
x = [random.gauss(0, 1) for _ in range(n)]
y = [sum(RH[i][j]*x[j] for j in range(n))/math.sqrt(n) for i in range(n)]
record("P4b Hadamard mix preserves norm", abs(norm2(x)-norm2(y)) < 1e-9,
       f"||x||^2={norm2(x):.10f} ||y||^2={norm2(y):.10f}")

# ---------- P5: H64 subset E8 (exact parity check) ----------
H64 = sylvester(64)
all_even = True
bad = []
for r in range(64):
    row = H64[r]
    for b in range(8):
        block = row[b*8:(b+1)*8]
        neg = sum(1 for v in block if v < 0)
        if neg % 2 != 0:
            all_even = False
            bad.append((r, b, neg))
record("P5 H64 rows -> E8 roots: even -sign parity in all 8x8 blocks (64/64)",
       all_even, f"violations={len(bad)} {bad[:5]}")
# E8 root norm check: block of +-1 scaled by 1/sqrt(8) has norm^2 = 8*(1/8) = 1
record("P5b E8 2nd-kind root norm^2 = 1 after 1/sqrt8 scaling",
       abs(8*(1/8) - 1.0) < 1e-15, "8*(1/8)=1 exactly")

# ---------- P6: E8 240-root count ----------
type1 = 0
for i in range(8):
    for j in range(i+1, 8):
        type1 += 4          # 4 sign combos
type2 = sum(1 for s in range(256) if bin(s).count('1') % 2 == 0)  # even # of -1 among 8
record("P6 E8 kissing configuration 112+128=240", type1 == 112 and type2 == 128 and type1+type2 == 240,
       f"type1={type1} type2={type2} total={type1+type2}")

# ---------- P7: MMSE attenuation law (Monte-Carlo, 4-level Lloyd-Max) ----------
# optimal 4-level quantizer for N(0,1): boundaries/levels from Lloyd-Max iteration
def lloyd_max(levels, iters=200):
    # init: quantiles
    import statistics
    bounds = [-1.5, 0.0, 1.5] if levels == 4 else None
    cent = [-2.0, -0.5, 0.5, 2.0] if levels == 4 else None
    for _ in range(iters):
        # update bounds = midpoints
        bounds = [(cent[i]+cent[i+1])/2 for i in range(len(cent)-1)]
        # update centroids = conditional means
        newc = []
        edges = [-math.inf] + bounds + [math.inf]
        for i in range(len(cent)):
            lo, hi = edges[i], edges[i+1]
            # E[X | lo<X<hi] for standard normal via numeric integration
            N = 20000
            xs = [lo + (hi-lo)*k/N for k in range(N+1)] if math.isfinite(lo) and math.isfinite(hi) else None
            if xs is None:
                # semi-infinite: integrate on truncated range
                a = lo if math.isfinite(lo) else hi-40
                b = hi if math.isfinite(hi) else lo+40
                xs = [a + (b-a)*k/N for k in range(N+1)]
            num = sum(x*math.exp(-x*x/2) for x in xs)
            den = sum(math.exp(-x*x/2) for x in xs)
            newc.append(num/den)
        cent = newc
    return bounds, cent
bounds, cent = lloyd_max(4)
def q4(x):
    for i, b in enumerate(bounds):
        if x < b: return cent[i]
    return cent[-1]
random.seed(7)
N = 40000
xs = [random.gauss(0, 1) for _ in range(N)]
qs = [random.gauss(0, 1) for _ in range(N)]   # independent query dims
num = sum(q_*q4(x) for q_, x in zip(qs, xs))/N
den = sum(q_*x for q_, x in zip(qs, xs))/N
nmse = sum((x-q4(x))**2 for x in xs)/N / 1.0
lhs = num/den if den != 0 else float('nan')
record("P7 MMSE law E[q.k_hat]/E[q.k] == 1-NMSE_K", abs(lhs-(1-nmse)) < 0.02,
       f"ratio={lhs:.4f} 1-NMSE={1-nmse:.4f} (NMSE={nmse:.4f}, 4-level Lloyd-Max)")

# ---------- P8: rank/expressivity ----------
# (a) RoPE relative property: q_m . k_n = q_0 . k_{n-m} after unwinding both by their positions
d = 4
q0 = [random.gauss(0, 1) for _ in range(d)]
k0 = [random.gauss(0, 1) for _ in range(d)]
theta = 0.5
m, npos = 3, 7
qm = rope_apply(q0, theta, m)
kn = rope_apply(k0, theta, npos)
lhs = dot(qm, kn)
rhs = dot(q0, rope_apply(k0, theta, npos-m))
record("P8a RoPE relative-position property q_m.k_n = q_0.k_{n-m}", abs(lhs-rhs) < 1e-9,
       f"lhs={lhs:.10f} rhs={rhs:.10f}")
# (b) gauge transform invertibility: mean-subtract + diag(w) + orthogonal RH, then invert
d = 8
T = 5
K = [[random.gauss(0, 1) for _ in range(d)] for _ in range(T)]
mu = [sum(K[t][i] for t in range(T))/T for i in range(d)]
sig = [math.sqrt(sum((K[t][i]-mu[i])**2 for t in range(T))/T) for i in range(d)]
w = [s**-0.25 for s in sig]
H8 = sylvester(8)
def fwd(k):
    r = [(k[i]-mu[i])*w[i] for i in range(d)]
    return [sum(H8[i][j]*r[j] for j in range(d))/math.sqrt(d) for i in range(d)]
def inv(y):
    r = [sum(H8[j][i]*y[j] for j in range(d))/math.sqrt(d) for i in range(d)]  # H^T = H for Sylvester
    return [r[i]/w[i]+mu[i] for i in range(d)]
maxerr = max(abs(a-b) for t in range(T) for a, b in zip(inv(fwd(K[t])), K[t]))
record("P8b gauge transform exactly invertible (rank/expressivity preserved pre-VQ)",
       maxerr < 1e-9, f"max|reconstruction err|={maxerr:.3e} over {T}x{d}")
# (c) rank of logit matrix preserved: gauge is per-key invertible => logit matrix L = Q K^T has same rank
random.seed(3)
Qq = [[random.gauss(0, 1) for _ in range(d)] for _ in range(4)]
Kk = [[random.gauss(0, 1) for _ in range(d)] for _ in range(6)]
def rank(mat, tol=1e-9):
    M = [row[:] for row in mat]
    rows, cols = len(M), len(M[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if abs(M[i][c]) > tol), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(rows):
            if i != r and abs(M[i][c]) > tol:
                f = M[i][c]/M[r][c]
                M[i] = [a-f*b for a, b in zip(M[i], M[r])]
        r += 1
    return r
L0 = [[dot(q, k) for k in Kk] for q in Qq]
mu2 = [sum(Kk[t][i] for t in range(6))/6 for i in range(d)]
sig2 = [max(math.sqrt(sum((Kk[t][i]-mu2[i])**2 for t in range(6))/6), 1e-4) for i in range(d)]
w2 = [s**-0.25 for s in sig2]
Kg = [fwd(k) for k in Kk]  # uses mu,w from K (close enough; rebuild properly)
# rebuild gauge on Kk specifically
def fwd2(k):
    r = [(k[i]-mu2[i])*w2[i] for i in range(d)]
    return [sum(H8[i][j]*r[j] for j in range(d))/math.sqrt(d) for i in range(d)]
Kg = [fwd2(k) for k in Kk]
L1 = [[dot(q, k) for k in Kg] for q in Qq]
record("P8c rank(logits) preserved under invertible gauge", rank(L0) == rank(L1),
       f"rank before={rank(L0)} after={rank(L1)} (of {len(L0)}x{len(L0[0])})")

# ---------- P9: E8-256 vs 1D 1-bit SNR (Monte-Carlo) ----------
random.seed(11)
# build E8-256 codebook as in lattices.py: 16 inner cross-polytope + 240 outer roots, radii fit by EM
def build_e8_256():
    vecs = []
    inv_sqrt2 = 1.0/math.sqrt(2.0)
    for i in range(8):
        for j in range(i+1, 8):
            for s1 in (-1.0, 1.0):
                for s2 in (-1.0, 1.0):
                    v = [0.0]*8; v[i] = s1*inv_sqrt2; v[j] = s2*inv_sqrt2
                    vecs.append(v)
    for signs in range(256):
        if bin(signs).count('1') % 2 == 0:
            vecs.append([ (1.0 if (signs>>b)&1==0 else -1.0)/math.sqrt(8.0) for b in range(8)])
    outer_u = vecs
    inner_u = [[ (1.0 if k==i else 0.0)*(1 if s>0 else -1) for k in range(8)] for i in range(8) for s in (-1,1)]
    X = [[random.gauss(0,1) for _ in range(8)] for _ in range(4000)]
    r_in, r_out = 1.45, 2.75
    for _ in range(12):
        cb = [[x*r_in for x in u] for u in inner_u] + [[x*r_out for x in u] for u in outer_u]
        cn2 = [norm2(c) for c in cb]
        assign = []
        for x in X:
            best, bi = -1e18, 0
            for i, c in enumerate(cb):
                sc = 2*dot(x, c)-cn2[i]
                if sc > best: best, bi = sc, i
            assign.append(bi)
        mi = [a for a in assign if a < 16]
        mo = [a for a in assign if a >= 16]
        if mi:
            r_in = sum(dot(X[t], inner_u[assign[t]]) for t in range(len(X)) if assign[t] < 16)/len(mi)
        if mo:
            r_out = sum(dot(X[t], outer_u[assign[t]-16]) for t in range(len(X)) if assign[t] >= 16)/len(mo)
    return [[x*r_in for x in u] for u in inner_u] + [[x*r_out for x in u] for u in outer_u]
cb = build_e8_256()
cn2 = [norm2(c) for c in cb]
def e8_quant(x):
    rms = math.sqrt(norm2(x)/8.0)
    xn = [v/rms for v in x]
    best, bi = -1e18, 0
    for i, c in enumerate(cb):
        sc = 2*dot(xn, c)-cn2[i]
        if sc > best: best, bi = sc, i
    return [v*rms for v in cb[bi]]
def scalar_1bit(x):
    # 1D 1-bit: sign(x)*E|X| per element (optimal 1-bit Gaussian = sign * sqrt(2/pi))
    a = math.sqrt(2.0/math.pi)
    return [a*(1 if v >= 0 else -1) for v in x]
N = 3000
se_e8 = se_1b = st = 0.0
for _ in range(N):
    x = [random.gauss(0, 1) for _ in range(8)]
    st += norm2(x)
    se_e8 += sum((a-b)**2 for a, b in zip(x, e8_quant(x)))
    se_1b += sum((a-b)**2 for a, b in zip(x, scalar_1bit(x)))
snr_e8 = 10*math.log10(st/se_e8)
snr_1b = 10*math.log10(st/se_1b)
record("P9 E8-256 (1.0 bpe) SNR > 1D 1-bit SNR (claimed +0.58 dB)", snr_e8 > snr_1b,
       f"E8-256 SNR={snr_e8:.2f} dB, 1D-1bit SNR={snr_1b:.2f} dB, delta={snr_e8-snr_1b:+.2f} dB")

print()
npass = sum(1 for _, ok, _ in results if ok)
print(f"==== {npass}/{len(results)} probes PASS ====")
for name, ok, detail in results:
    if not ok:
        print("FAILED:", name, "->", detail)
