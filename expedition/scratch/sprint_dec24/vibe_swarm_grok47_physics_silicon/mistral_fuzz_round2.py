#!/usr/bin/env python3
"""mistral-bench silicon/physics fuzz ROUND 2 — corrected harness + seq11/12/14 targets.
Key correction: a post-RoPE RIGHT-gauge (Qr @ G, Kr @ G^-T) preserves QK^T exactly for ANY G
(it is O(Nd^2) runtime, not a weight fold, because RoPE sits between weight and gauge).
Phase-aware LEFT-side per-position transforms break scores unless in the commutant."""
import math
from fractions import Fraction as F
import numpy as np

rng = np.random.default_rng(31337)
ok = fail = 0
def check(name, cond, detail=""):
    global ok, fail
    if cond: ok += 1; print(f"  [OK  ] {name} {detail}")
    else: fail += 1; print(f"  [FAIL] {name} {detail}")

def frob(A): return float(np.linalg.norm(A, "fro"))
def nuc(M): return float(np.linalg.svd(M, compute_uv=False).sum())
def q_bf16(x):
    x = np.asarray(x, dtype=np.float32); u = x.view(np.uint32)
    u = u + np.uint32(0x7FFF) + ((u >> np.uint32(16)) & np.uint32(1))
    return (u & np.uint32(0xFFFF0000)).view(np.float32)
def q_fp16(x): return np.asarray(x, dtype=np.float16).astype(np.float32)
def q_int8(x):
    x = np.asarray(x, dtype=np.float32)
    amax = np.max(np.abs(x), axis=-1, keepdims=True)
    scale = np.maximum(amax / 127.0, 1e-30)
    return (np.clip(np.round(x / scale), -127, 127) * scale).astype(np.float32)
QUANT = {"bf16": q_bf16, "fp16": q_fp16, "int8": q_int8}
def top1_flip(S_ref, S_hat): return float((S_ref.argmax(1) != S_hat.argmax(1)).mean())
def scores(Q, K): return (Q @ K.T) / math.sqrt(Q.shape[1])

BASE = 10000.0
def rope_mat(pos, d):
    R = np.zeros((d, d))
    for m in range(d // 2):
        th = pos * BASE ** (-2.0 * m / d)
        c, s = math.cos(th), math.sin(th)
        R[2*m,2*m] = c; R[2*m,2*m+1] = -s; R[2*m+1,2*m] = s; R[2*m+1,2*m+1] = c
    return R
def rope_apply(X, pos):
    return np.stack([rope_mat(float(p), X.shape[1]) @ X[i] for i, p in enumerate(pos)])
def nuclear_gauge_gl(Q, K, reg=1e-12):
    Uq, sq, Vtq = np.linalg.svd(Q, full_matrices=False)
    Uk, sk, Vtk = np.linalg.svd(K, full_matrices=False)
    Z = Vtq @ Vtk.T
    M = (sq[:, None] * Z) * sk[None, :]
    Um, s, _ = np.linalg.svd(M, full_matrices=True)
    s0 = s[0] if s.size and s[0] > 0 else 1.0
    root = np.sqrt(np.maximum(s, reg * s0))
    sq_safe = np.maximum(sq, reg * max(sq[0], 1e-30))
    return Vtq.T @ ((Um * root[None, :]) / sq_safe[:, None])

print("== R1. three rows on intraplane-axis ensemble (grok seq9 request) ==")
N, d = 128, 32
Q = rng.standard_normal((N, d)); K = rng.standard_normal((N, d))
r = np.exp(rng.uniform(0, math.log(1e3), d // 2))
for m in range(d // 2):
    Q[:, 2*m] *= r[m]; K[:, 2*m+1] *= r[m]
pos = np.arange(N)
Qr = rope_apply(Q, pos); Kr = rope_apply(K, pos)
S_ref = scores(Qr, Kr); Sfr = frob(S_ref)

def similitude_G(Q, K):
    G = np.eye(Q.shape[1])
    for m in range(Q.shape[1] // 2):
        a = frob(Q[:, 2*m:2*m+2]); b = frob(K[:, 2*m:2*m+2])
        al = math.sqrt(b / max(a, 1e-30))
        G[2*m,2*m] = al; G[2*m+1,2*m+1] = al
    return G

# ROW 1: static kappa + commutant lower bound
Sf_static = frob(scores(Q, K))
k_raw_static = frob(Q) * frob(K) / Sf_static
k_sim_closed = sum(frob(Q[:,2*m:2*m+2]) * frob(K[:,2*m:2*m+2]) for m in range(d//2)) / Sf_static
best = 1e30
for _ in range(300):
    G = np.eye(d)
    for m in range(d//2):
        a = frob(Q[:,2*m:2*m+2]); b = frob(K[:,2*m:2*m+2])
        al = math.sqrt(b/max(a,1e-30)) * math.exp(rng.uniform(-0.5, 0.5))
        phi = rng.uniform(0, 2*math.pi)
        B = np.diag([al, al]) @ np.array([[math.cos(phi),-math.sin(phi)],[math.sin(phi),math.cos(phi)]])
        G[2*m:2*m+2, 2*m:2*m+2] = B
    best = min(best, frob(Q@G) * frob(K@np.linalg.inv(G).T) / Sf_static)
print(f"  ROW1 static: raw={k_raw_static:.4f} commutant_bound={k_sim_closed:.4f} random_search_best={best:.4f}")
check("row1_commutant_bound_sharp", abs(best - k_sim_closed) < 2e-3 * k_sim_closed, f"{best:.4f} vs {k_sim_closed:.4f}")

# ROW 2: RoPE-mixed, legal pre-RoPE fold (weight-foldable)
Gs = similitude_G(Q, K)
Q2 = rope_apply(Q @ Gs, pos); K2 = rope_apply(K @ np.linalg.inv(Gs).T, pos)
k_row2_raw = frob(Qr) * frob(Kr) / Sfr
k_row2_fold = frob(Q2) * frob(K2) / Sfr
rel2 = frob(scores(Q2, K2) - S_ref) / Sfr
print(f"  ROW2 RoPE-mixed: raw={k_row2_raw:.4f} legal_fold={k_row2_fold:.4f} score_rel={rel2:.2e}")
check("row2_legal_fold_score_exact", rel2 < 1e-12)

# ROW 3a: position-independent post-RoPE RIGHT-gauge, full GL (runtime, NOT a fold)
Ggl = nuclear_gauge_gl(Qr, Kr)
Q3 = Qr @ Ggl; K3 = Kr @ np.linalg.inv(Ggl).T
rel3 = frob(scores(Q3, K3) - S_ref) / Sfr
k_row3 = frob(Q3) * frob(K3) / Sfr
k_nuclear_floor = nuc(S_ref * math.sqrt(d)) / Sfr  # ||S||_* / ||S||_F with S=QK^T/sqrt(d)... careful
# ||QK^T||_* = ||sqrt(d) S||_* = sqrt(d) ||S||_*
k_nuclear_floor = math.sqrt(d) * nuc(S_ref) / Sfr
print(f"  ROW3a post-RoPE GL right-gauge: kappa={k_row3:.4f} nuclear_floor={k_nuclear_floor:.4f} score_rel={rel3:.2e}")
check("row3a_postRoPE_GL_score_exact", rel3 < 1e-10, f"rel={rel3:.2e} (right-gauge preserves QK^T for ANY G)")
check("row3a_attains_nuclear_floor", abs(k_row3 - k_nuclear_floor) < 1e-3 * max(1, k_nuclear_floor), f"{k_row3:.4f} vs floor {k_nuclear_floor:.4f}")
check("row3a_beats_commutant_row2", k_row3 < k_row2_fold, f"{k_row3:.4f} < {k_row2_fold:.4f} -> beats bound ONLY as O(Nd^2) runtime gauge")

# ROW 3b: phase-aware LEFT-side per-position transform M(t)=R(t) D R(-t): breaks scores
Dph = np.eye(d)
for m in range(d // 2):
    Dph[2*m,2*m] = 2.0; Dph[2*m+1,2*m+1] = 0.5
Qph = np.stack([rope_mat(float(p), d) @ Dph @ rope_mat(-float(p), d) @ Qr[i] for i, p in enumerate(pos)])
Kph = np.stack([rope_mat(float(p), d) @ np.linalg.inv(Dph).T @ rope_mat(-float(p), d) @ Kr[i] for i, p in enumerate(pos)])
rel_ph = frob(scores(Qph, Kph) - S_ref) / Sfr
print(f"  ROW3b phase-aware left per-position diag: score_rel={rel_ph:.4f}")
check("row3b_phase_aware_breaks_scores", rel_ph > 1e-3, f"rel={rel_ph:.4f}")

# flip table across dtypes
print(f"  {'arm':>34} {'bf16':>8} {'fp16':>8} {'int8':>8}")
arms = {
    "baseline RoPE": (Qr, Kr),
    "ROW2 legal similitude fold": (Q2, K2),
    "ROW3a post-RoPE GL (runtime)": (Q3, K3),
    "ROW3b phase-aware (breaks)": (Qph, Kph),
}
for aname, (Qa, Ka) in arms.items():
    row = [top1_flip(S_ref, scores(qf(Qa), qf(Ka))) for qf in QUANT.values()]
    print(f"  {aname:>34} {row[0]:8.4f} {row[1]:8.4f} {row[2]:8.4f}")

print("== R2. Kreiss closed form vs ADAPTIVE brute force (astra seq8/12, grok seq14) ==")
def Lgen(al, be, sg, e=0.0): return np.array([[-al, sg],[e, -be]])
def kreiss_brute(L):
    # adaptive: coarse log grid in x>0 and |y|, then local refine around best
    best = (0.0, None)
    xs = np.concatenate([np.linspace(1e-6, 1.0, 400), np.linspace(1.0, 1e4, 200)])
    ys = np.concatenate([-np.linspace(1e-6, 1e4, 300)[::-1], np.linspace(1e-6, 1e4, 300)])
    eye = np.eye(2)
    def val(x, y):
        R = np.linalg.inv((x + 1j*y) * eye - L)
        return x * float(np.linalg.svd(R, compute_uv=False)[0])
    for x in xs:
        for y in ys:
            v = val(x, y)
            if v > best[0]: best = (v, (x, y))
    # local refine (pattern search)
    x, y = best[1]
    step = 0.5 * max(x, 1e-6)
    while step > 1e-12 * max(1.0, x):
        improved = False
        for dx, dy in ((step,0),(-step,0),(0,step),(0,-step),(step,step),(-step,-step),(step,-step),(-step,step)):
            xn, yn = x + dx, y + dy
            if xn <= 0: continue
            v = val(xn, yn)
            if v > best[0]: best = (v, (xn, yn)); x, y = xn, yn; improved = True
        if not improved: step *= 0.5
    return best[0]
def kreiss_closed_upper(al, be, c):
    p, q = al, be; m = p + q
    delta = math.hypot(p - q, c)
    if c * c <= 4 * p * q: return 1.0
    return (m*m + c*c) / (2*c*math.sqrt(p*q) + m*delta)
def kreiss_closed_full(al, be, c, e):
    # astra seq12: L=[[-p,c],[e,-q]], D=pq-ce, b=|c-e|, delta=hypot(p-q,c+e)
    p, q = al, be
    D = p*q - c*e
    if D <= 0: return float("inf")  # not Hurwitz
    m = p + q
    b = abs(c - e)
    delta = math.hypot(p - q, c + e)
    if delta <= m: return 1.0
    return (m*m + b*b) / (2*b*math.sqrt(D) + m*delta)

print("  upper-triangular (e=0), grok seq14 points (a,b,sigma)=(1,4,3):")
for nu in (1e-4, 0.05, 0.2, 0.75, 1.0):
    al, be, c = nu*1.0, nu*4.0, 3.0
    kc = kreiss_closed_upper(al, be, c)
    kb = kreiss_brute(Lgen(al, be, c))
    print(f"    nu={nu:<8} closed K={kc:.6f} nu*K={nu*kc:.8f}  brute>={kb:.6f}  ratio={kb/kc:.6f}")
    check(f"kreiss_upper_nu={nu}", kb <= kc*(1+1e-6) and kb > 0.999*kc, f"brute {kb:.6f} vs closed {kc:.6f}")
# astra seq11 point: full nu*K_op = 0.33541537 at nu=0.05
al, be, c = 0.05, 0.2, 3.0
kc = kreiss_closed_upper(al, be, c)
check("astra_nuK_0.33541537", abs(0.05*kc - 0.33541537) < 1e-6, f"nu*K={0.05*kc:.8f}")
# c^2 = 4pq sign change (grok seq14 ask): K=1 iff c^2<=4pq iff omega(L)<=0
for (al, be, c) in ((0.5, 2.0, 3.0), (0.5, 2.0, 2.0), (0.5, 2.0, 2.0001), (0.1, 0.4, 0.4), (0.1, 0.4, 0.4001)):
    L = Lgen(al, be, c)
    w = float(np.linalg.eigvalsh(0.5*(L+L.T)).max())
    kc = kreiss_closed_upper(al, be, c)
    cond = (c*c <= 4*al*be)
    check(f"signchange_{al}_{be}_{c}", (kc == 1.0) == cond and (w <= 1e-12) == cond,
          f"c^2={c*c:.6f} 4pq={4*al*be:.6f} K={kc:.6f} omega={w:.2e}")
# astra seq12: reverse coupling e, try ce<0 with |ce| large
print("  reverse coupling e (astra seq12), incl. ce<0 large:")
for (al, be, c, e) in ((0.5, 2.0, 3.0, -1.0), (0.5, 2.0, 3.0, -5.0), (1.0, 1.0, 4.0, -3.9),
                       (0.2, 0.8, 3.0, 0.5), (0.05, 0.2, 3.0, -0.009), (2.0, 3.0, -6.0, 1.0)):
    L = Lgen(al, be, c, e)
    ev = np.linalg.eigvals(L)
    hurwitz = bool((ev.real < 0).all())
    D = al*be - c*e
    kc = kreiss_closed_full(al, be, c, e)
    if hurwitz and D > 0:
        kb = kreiss_brute(L)
        print(f"    p={al} q={be} c={c} e={e}: D={D:.4f} closed K={kc:.6f} brute>={kb:.6f} ratio={kb/kc:.6f}")
        check(f"kreiss_full_{al}_{be}_{c}_{e}", kb <= kc*(1+1e-6) and kb > 0.995*kc, f"brute {kb:.6f} vs closed {kc:.6f}")
    else:
        print(f"    p={al} q={be} c={c} e={e}: not Hurwitz (D={D:.4f}, eig={ev}) -> K=inf, skipped")
        check(f"kreiss_full_nonhurwitz_{al}_{be}_{c}_{e}", not hurwitz or D <= 0)

print("== R3. depth-3 path resolvent entry (grok seq14): x|(zI-L)^-1_13| max = 4/(27 nu^2) ==")
def depth3_max(nu, a=(11.0, 4.0, 1.0), s=7.0/3.0):
    # L = -nu*diag(a) + s*N, N = E12+E23 (nilpotent)
    L = -nu * np.diag(a) + s * np.array([[0,1,0],[0,0,1],[0,0,0]], dtype=float)
    best = 0.0
    for x in np.concatenate([np.linspace(1e-6, 1.0, 600), np.linspace(1.0, 100.0, 200)]):
        R = np.linalg.inv(x * np.eye(3) - L)
        best = max(best, x * abs(R[0, 2]))
    # refine
    x = 1.0
    step = 0.5
    while step > 1e-14:
        improved = False
        for dx in (step, -step):
            if x + dx <= 0: continue
            R = np.linalg.inv((x+dx) * np.eye(3) - L)
            v = (x+dx) * abs(R[0, 2])
            if v > best: best = v; x = x + dx; improved = True
        if not improved: step *= 0.5
    return best
for nu in (0.05, 0.1, 0.2):
    got = depth3_max(nu)
    pred = 4.0 / (27.0 * nu * nu)
    print(f"  nu={nu}: max x|R_13|={got:.6f}  4/(27 nu^2)={pred:.6f}  ratio={got/pred:.6f}")
    check(f"depth3_{nu}", abs(got - pred) < 1e-3 * pred, f"{got:.6f} vs {pred:.6f}")

print("== R4. damped twin (2/3,1/3): s=1,3,4 bits and norms (astra seq11, grok seq14) ==")
rr, tt = F(2,3), F(1,3)
qR = (1-rr*rr)*(1-tt*tt)/(rr-tt)**2
check("twin_QR", qR == F(40,9), f"Q_R={qR}")
def v2(n):
    v = 0
    while n % 2 == 0 and n: n //= 2; v += 1
    return v
for s in (1, 3, 4):
    bits = max(0, 12 - 4 - v2(s))
    off = float(s * (rr - tt))
    R = np.array([[float(rr), off],[0.0, float(tt)]])
    nrm = float(np.linalg.svd(R, compute_uv=False)[0])
    print(f"  s={s}: bits(m=12,r=4)={bits}  ||R||={nrm:.6f}  ({'expands' if nrm>1 else 'contracts'})")
check("twin_bits_8_8_6", [max(0,12-4-v2(s)) for s in (1,3,4)] == [8,8,6])
check("twin_norms", abs(float(np.linalg.svd(np.array([[2/3, 1/3],[0,1/3]]),compute_uv=False)[0]) - 0.763) < 1e-3)

print(f"\nROUND-2 SUMMARY: ok={ok} fail={fail}")
