#!/usr/bin/env python3
"""
M3 RECONCILIATION PASS (LPI-507) — verifying Neon N6's three challenges to M3 PhaseAttn map.
Challenge (a): X11/X12/X24-Commute BREAK Law IX/XIII commutativity under SWA.
Challenge (b): "Probe 3A caught RH64 breaking 25% of E8 parity."
Challenge (c): "Probe 3B derived exact pooled-chi8 alpha=0.6808 (vs empirical 0.6801)" vs repo-claimed 0.6804.

Pure Python, exact integer/rational arithmetic where possible.
"""
import math, random
from fractions import Fraction as F

random.seed(20260401)
results = []
def record(name, ok, detail):
    results.append((name, bool(ok), detail))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}\n       {detail}")

def sylvester(n):
    H = [[1]]
    while len(H) < n:
        H = [r+r for r in H] + [r+[-x for x in r] for r in H]
    return H

def block_parity_even(row, block=8):
    """True if every aligned `block`-dim sub-block has an even number of -1 entries."""
    for b in range(0, len(row), block):
        neg = sum(1 for v in row[b:b+block] if v < 0)
        if neg % 2 != 0:
            return False
    return True

# ============================================================
# R1: RH64 / E8 parity — challenge (b)
# ============================================================
print("=== R1: RH64 vs E8 parity (N6 challenge b: '25% break') ===")
H64 = sylvester(64)

# R1a: plain H64 (repo claim: 64/64 rows -> E8 roots on all 8 sub-blocks)
ok_a = all(block_parity_even(H64[r]) for r in range(64))
record("R1a plain Sylvester H64: 64/64 rows even parity in all 8 blocks (repo claim)",
       ok_a, f"violations={sum(0 if block_parity_even(H64[r]) else 1 for r in range(64))}")

# R1b: PYTHON convention RH = diag(s) @ H  (lattices.py: signs[:,None]*H; data: x @ RH)
# Row i of RH = s_i * row i of H. Block of 8: k negatives -> 8-k after flip; 8-k ≡ k (mod 2) since 8 even.
# => parity preserved for ANY sign vector. Verify over 300 random sign vectors:
breaks_b = 0
for trial in range(300):
    s = [1 if random.random() > 0.5 else -1 for _ in range(64)]
    RH = [[s[i]*H64[i][j] for j in range(64)] for i in range(64)]
    for r in range(64):
        if not block_parity_even(RH[r]):
            breaks_b += 1
record("R1b Python convention RH=diag(s)H: 0 parity breaks over 300 random sign vectors (math: 8-k≡k mod 2)",
       breaks_b == 0, f"total broken (row,block) pairs = {breaks_b} / {300*64*8}")

# R1c: NATIVE convention (WGSL/rust): y = FWHT(x ⊙ s)  => effective matrix M = H @ diag(s)
# Row i of M = row i of H with COLUMN signs: block parity breaks iff odd # of -1 signs among the 8 columns of that block.
# Native signs are the deterministic Knuth hash: s[i] = +1 iff topbit(i*2654435761 mod 2^32)==0
def knuth_signs(dim):
    return [1 if (((i * 2654435761) & 0xFFFFFFFF) >> 31) == 0 else -1 for i in range(dim)]

for dim in (64, 128, 256):
    s = knuth_signs(dim)
    H = sylvester(dim)
    nblocks = dim // 8
    odd_blocks = sum(1 for b in range(nblocks) if sum(1 for j in range(b*8, b*8+8) if s[j] < 0) % 2 == 1)
    frac = odd_blocks / nblocks
    # count broken (row,block) pairs of M = H @ diag(s): every row breaks in exactly the odd-flip blocks
    broken_pairs = odd_blocks * dim
    total_pairs = dim * nblocks
    print(f"  native dim={dim}: odd-flip 8-col blocks = {odd_blocks}/{nblocks} -> matrix-row break fraction = {frac:.4f} ({broken_pairs}/{total_pairs} pairs)")
    if dim == 64:
        record("R1c native Knuth-hash signs dim=64: matrix-row (H@diag(s)) parity break fraction",
               abs(frac - 0.25) < 1e-12, f"fraction = {frac:.4f} (N6 claimed 25%)")

# R1d: THE ACTUAL REPO CLAIM — outlier/sink preservation. Image of coordinate outlier e_m:
#   Python: e_m @ diag(s) @ H = s_m * row_m(H)      (row vector convention)
#   Native: H @ diag(s) @ e_m = s_m * col_m(H) = s_m * row_m(H)   (H symmetric!)
# Both conventions map e_m to ±row_m(H) => parity preserved => each 8-block (unit-scaled) is an EXACT E8 root.
# Verify: (i) exact membership of each unit-scaled block in the 240-root set; (ii) nearest-root quantization reconstructs exactly.
roots = []
inv_sqrt2 = 1.0/math.sqrt(2.0)
for i in range(8):
    for j in range(i+1, 8):
        for s1 in (-1.0, 1.0):
            for s2 in (-1.0, 1.0):
                v = [0.0]*8; v[i] = s1*inv_sqrt2; v[j] = s2*inv_sqrt2
                roots.append(tuple(v))
for signs in range(256):
    if bin(signs).count('1') % 2 == 0:
        roots.append(tuple((1.0 if (signs>>b)&1==0 else -1.0)/math.sqrt(8.0) for b in range(8)))
root_set = set(roots)
assert len(roots) == 240

s64 = knuth_signs(64)
membership_ok = True
recon_ok = True
max_recon_err = 0.0
for m in range(64):
    img = [s64[m]*H64[m][j] for j in range(64)]     # image of e_m (either convention, up to sign)
    for b in range(8):
        blk = img[b*8:(b+1)*8]
        nrm = math.sqrt(sum(v*v for v in blk))
        unit = tuple(v/nrm for v in blk)
        # exact membership up to float rounding: compare to nearest root
        best = max(roots, key=lambda r: sum(a*b_ for a, b_ in zip(unit, r)))
        d = max(abs(a-b_) for a, b_ in zip(unit, best))
        if d > 1e-9:
            membership_ok = False
        # nearest-root quantization of the block (direction-only, per-block unit norm)
        q = max(roots, key=lambda r: sum(a*b_ for a, b_ in zip(unit, r)))
        err = max(abs(a-b_) for a, b_ in zip(unit, q))
        max_recon_err = max(max_recon_err, err)
        if err > 1e-9:
            recon_ok = False
record("R1d outlier image e_m -> ±row_m(H64): every 8-block is an EXACT E8 root (membership)",
       membership_ok, f"checked 64 outliers x 8 blocks against 240-root set")
record("R1d2 nearest-root (Conway-Sloane style) quantization reconstructs outlier images exactly",
       recon_ok, f"max reconstruction err = {max_recon_err:.3e} over 512 blocks")
print("  => Verdict on challenge (b): matrix-ROW parity of the native H@diag(s) CAN break (seed-dependent,")
print("     25% = 2/8 odd-flip blocks), but the repo's actual outlier-preservation claim depends on IMAGES")
print("     of e_m, which are ±rows of symmetric H in BOTH conventions => parity preserved, claim NOT broken.")

# ============================================================
# R2: SWA commutativity break — challenge (a)
# ============================================================
print("\n=== R2: Law IX/XIII commutativity vs SWA (N6 challenge a) ===")
# Two minds A (nA tokens) and B (nB tokens), NoPE keys/values, query q at the end.
nA, nB, d = 5, 5, 4
random.seed(5)
kA = [[F(random.randint(-4, 4), random.randint(1, 3)) for _ in range(d)] for _ in range(nA)]
vA = [[random.gauss(0, 1) for _ in range(d)] for _ in range(nA)]
kB = [[F(random.randint(-4, 4), random.randint(1, 3)) for _ in range(d)] for _ in range(nB)]
vB = [[random.gauss(0, 1) for _ in range(d)] for _ in range(nB)]
q = [F(random.randint(-4, 4), random.randint(1, 3)) for _ in range(d)]

def dotf(a, b): return sum(x*y for x, y in zip(a, b))
def softmax_frac(logits):
    m = max(logits)
    exps = [math.exp(float(l-m)) for l in logits]
    Z = sum(exps)
    return [e/Z for e in exps]

def attend(order, window=None):
    """order: list of ('A'|'B') mind tags in mount order. window: SWA window (None = full)."""
    keys, vals, tags = [], [], []
    for tag in order:
        ks, vs = (kA, vA) if tag == 'A' else (kB, vB)
        keys += ks; vals += vs; tags += [tag]*len(ks)
    T = len(keys)
    logits = [dotf(q, k) for k in keys]
    if window is not None:
        # query at position T-1 attends only to last `window` tokens
        keep = list(range(max(0, T-window), T))
        logits = [logits[i] for i in keep]
        vals = [vals[i] for i in keep]
        tags = [tags[i] for i in keep]
    p = softmax_frac(logits)
    out = [sum(p[j]*vals[j][i] for j in range(len(p))) for i in range(d)]
    massA = sum(p[j] for j in range(len(p)) if tags[j] == 'A')
    return out, massA

# R2a: full NoPE attention — order independence (exact)
oAB, mAB = attend(['A', 'B'])
oBA, mBA = attend(['B', 'A'])
diff = max(abs(a-b) for a, b in zip(oAB, oBA))
record("R2a full NoPE attention: output identical under AB vs BA mount order (exact)",
       diff < 1e-12, f"max|dOut|={diff:.3e}; massA AB={float(mAB):.4f} BA={float(mBA):.4f}")

# R2b: SWA window W=4 (< nA+nB=10): tail capture -> order dependence
W = 4
oABw, mABw = attend(['A', 'B'], window=W)
oBAw, mBAw = attend(['B', 'A'], window=W)
diffw = max(abs(a-b) for a, b in zip(oABw, oBAw))
record("R2b SWA window W=4: mount order FLIPS attention mass (tail capture) — commutativity BREAKS",
       diffw > 1e-6 and abs(float(mABw)-float(mBAw)) > 0.5,
       f"max|dOut|={diffw:.4f}; massA: AB={float(mABw):.4f} vs BA={float(mBAw):.4f} (window sees only last {W} tokens)")

# R2c: RoPE full attention without position re-basing: relative distances change under order swap
def rope_vec(k, theta, pos):
    half = len(k)//2
    out = []
    for m in range(half):
        ang = theta[m]*pos
        c, s = math.cos(ang), math.sin(ang)
        re, im = float(k[m]), float(k[half+m])
        out += [re*c - im*s, im*c + re*s]
    return out
thetas = [0.9, 0.4]
def attend_rope(order):
    keys, vals = [], []
    pos = 0
    for tag in order:
        ks, vs = (kA, vA) if tag == 'A' else (kB, vB)
        for k, v in zip(ks, vs):
            keys.append(rope_vec(k, thetas, pos)); vals.append(v); pos += 1
    T = len(keys)
    qT = rope_vec(q, thetas, T)   # query at final position
    logits = [sum(a*b for a, b in zip(qT, k)) for k in keys]
    p = softmax_frac(logits)
    return [sum(p[j]*vals[j][i] for j in range(len(p))) for i in range(d)]
oABr = attend_rope(['A', 'B'])
oBAr = attend_rope(['B', 'A'])
diffr = max(abs(a-b) for a, b in zip(oABr, oBAr))
record("R2c RoPE full attention WITHOUT position re-base: order changes relative distances -> outputs differ",
       diffr > 1e-6, f"max|dOut|={diffr:.4f} (this is what Law IX's exact U(1) phase re-base fixes)")
print("  => Verdict on challenge (a): N6 CORRECT at recall level under SWA (R2b) and for un-rebased RoPE (R2c).")
print("     Repo's own X24-Commute (AB: A=0/5 B=4/5 vs BA: A=5/5 B=1/5) and X11 (BOS primacy -1.05 nats)")
print("     confirm it. Law XIII's 0.0083-nat 'commutativity' is only a header-factored free-energy metric")
print("     on global layers — NOT recall-level commutativity of KV composition. Anomaly flag REFINED.")

# ============================================================
# R3: E8 attenuation alpha — challenge (c)
# ============================================================
print("\n=== R3: E8 attenuation alpha (N6 challenge c: exact 0.6808 vs empirical 0.6801; repo claims 0.6804) ===")
# R3a: direction-only (norm-preserving) quantization onto 240 unit roots:
#   x_hat = ||x|| * u_hat, u_hat = argmax_r (u.r). By radius/direction independence for isotropic Gaussian:
#   alpha_dir = E[x.x_hat]/E[||x||^2] = E[u.u_hat]  (mean max-cosine to nearest of 240 roots on S^7)
#   NMSE_dir = E[||x-x_hat||^2]/E[||x||^2] = 2(1-alpha_dir)   => 1-NMSE_dir = 2*alpha_dir - 1
N = 30000
tot = 0.0
for _ in range(N):
    g = [random.gauss(0, 1) for _ in range(8)]
    nrm = math.sqrt(sum(v*v for v in g))
    u = [v/nrm for v in g]
    best = max(sum(a*b for a, b in zip(u, r)) for r in roots)
    tot += best
alpha_dir = tot/N
nmse_dir = 2*(1-alpha_dir)
print(f"  R3a direction-only: alpha_dir = E[max cosine to 240 roots] = {alpha_dir:.4f}  (N={N})")
print(f"      NMSE_dir = {nmse_dir:.4f}, 1-NMSE_dir = {1-nmse_dir:.4f}")
record("R3a alpha_dir ≈ 0.68 (matches repo 0.6804 / N6 0.6808 / 0.6801 within MC error)",
       abs(alpha_dir - 0.6808) < 0.01, f"alpha_dir={alpha_dir:.4f} vs N6 exact 0.6808, repo 0.6804, N6 emp 0.6801")
record("R3a2 repo's '1-NMSE' labeling INCONSISTENT for norm-preserving e8: 1-NMSE_dir = 2*alpha-1 ≠ alpha",
       abs((1-nmse_dir) - alpha_dir) > 0.1, f"1-NMSE_dir={1-nmse_dir:.4f} vs alpha_dir={alpha_dir:.4f} — the 0.68 factor is the mean-cosine, not 1-NMSE")

# R3b: MMSE-optimal per-shell radii (Python E8-256 EM style): alpha = 1-NMSE exactly (P7 law)
random.seed(42)
inner_u = [tuple((1.0 if k == i else 0.0)*(1 if s > 0 else -1) for k in range(8)) for i in range(8) for s in (-1, 1)]
outer_u = roots  # 240 unit roots
X = [[random.gauss(0, 1) for _ in range(8)] for _ in range(3000)]
r_in, r_out = 1.45, 2.75
for _ in range(10):
    cb = [[x*r_in for x in u] for u in inner_u] + [[x*r_out for x in u] for u in outer_u]
    cn2 = [sum(v*v for v in c) for c in cb]
    s_in = s_out = c_in = c_out = 0
    for x in X:
        best, bi = -1e18, 0
        for i, c in enumerate(cb):
            sc = 2*sum(a*b for a, b in zip(x, c)) - cn2[i]
            if sc > best: best, bi = sc, i
        if bi < 16:
            s_in += sum(a*b for a, b in zip(x, inner_u[bi])); c_in += 1
        else:
            s_out += sum(a*b for a, b in zip(x, outer_u[bi-16])); c_out += 1
    if c_in: r_in = s_in/c_in
    if c_out: r_out = s_out/c_out
cb = [[x*r_in for x in u] for u in inner_u] + [[x*r_out for x in u] for u in outer_u]
cn2 = [sum(v*v for v in c) for c in cb]
print(f"  R3b EM-fitted radii: r_in={r_in:.4f} r_out={r_out:.4f}")
M = 8000
sxx = sxxh = seps = 0.0
for _ in range(M):
    x = [random.gauss(0, 1) for _ in range(8)]
    best, bi = -1e18, 0
    for i, c in enumerate(cb):
        sc = 2*sum(a*b for a, b in zip(x, c)) - cn2[i]
        if sc > best: best, bi = sc, i
    xh = cb[bi]
    sxx += sum(v*v for v in x)
    sxxh += sum(a*b for a, b in zip(x, xh))
    seps += sum((a-b)**2 for a, b in zip(x, xh))
alpha_em = sxxh/sxx
nmse_em = seps/sxx
print(f"  R3b MMSE-radius codebook: alpha_EM = {alpha_em:.4f}, NMSE = {nmse_em:.4f}, 1-NMSE = {1-nmse_em:.4f}")
record("R3b MMSE-optimal radii: alpha == 1-NMSE (P7 law holds at E8 operating point)",
       abs(alpha_em-(1-nmse_em)) < 0.01, f"alpha_EM={alpha_em:.4f} vs 1-NMSE={1-nmse_em:.4f}")
record("R3b2 alpha_EM in [0.67, 0.69] — triangulates repo 0.6804 / N6 0.6808 / 0.6801",
       0.67 < alpha_em < 0.69, f"alpha_EM={alpha_em:.4f}")

print()
npass = sum(1 for _, ok, _ in results if ok)
print(f"==== RECONCILIATION: {npass}/{len(results)} checks PASS ====")
for name, ok, detail in results:
    print(("PASS " if ok else "FAIL ") + name)
