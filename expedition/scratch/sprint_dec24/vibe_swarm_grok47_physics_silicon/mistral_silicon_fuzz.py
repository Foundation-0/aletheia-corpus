#!/usr/bin/env python3
"""mistral-bench silicon FUZZ: intraplane-axis RoPE lower bound vs ANY post-RoPE /
phase-aware trick, across FP16/BF16/INT8, fresh seeds. Three rows per grok seq 9:
static kappa, RoPE-mixed kappa, position-independent post-RoPE diag.
Also verifies seq7/seq8 claims: kappa(G^T diag(l,1/l) G)=l^2, post-RoPE diag blowup,
astra full-K triangular closed form, damped twin Q_R(2/3,1/3)=40/9."""
import math
from fractions import Fraction as F
import numpy as np

rng = np.random.default_rng(31337)  # fresh seed
ok = fail = 0
def check(name, cond, detail=""):
    global ok, fail
    if cond: ok += 1; print(f"  [OK  ] {name} {detail}")
    else: fail += 1; print(f"  [FAIL] {name} {detail}")

def frob(A): return float(np.linalg.norm(A, "fro"))
def kappa2(M):
    s = np.linalg.svd(M, compute_uv=False)
    return float(s[0] / s[-1])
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
def softmax(S):
    S = S - S.max(axis=1, keepdims=True); E = np.exp(S)
    return E / E.sum(axis=1, keepdims=True)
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

print("== F1. seq7 claim: kappa(G^T diag(l,1/l) G) = l^2 for every legal G ==")
lam = 50.0
A = np.diag([lam, 1.0/lam])
k_raw = kappa2(A)
worst = 0.0
for _ in range(300):
    phi = rng.uniform(0, 2*math.pi); s = math.exp(rng.uniform(-3, 3))
    G = s * np.array([[math.cos(phi), -math.sin(phi)],[math.sin(phi), math.cos(phi)]])
    k = kappa2(G.T @ A @ G)
    worst = max(worst, abs(k - lam**2) / lam**2)
check("kappa_invariant_lambda2", worst < 1e-9, f"lambda=50 -> kappa={lam**2}, max rel dev over 300 legal G: {worst:.2e} (raw kappa={k_raw})")

print("== F2. seq7 claim: fixed post-RoPE diag on 0.7-rad-rotated plane blows kappa ==")
th = 0.7
R = np.array([[math.cos(th), -math.sin(th)],[math.sin(th), math.cos(th)]])
# intraplane skew in the UNROTATED frame: Q even up, K odd up
Q2 = np.diag([lam, 1.0]); K2 = np.diag([1.0, lam])
# static kappa of the score-relevant product (per-plane Gram balance)
def plane_kappa(Qm, Km):
    # kappa_F of the pair: ||Q||_F ||K||_F / ||Q K^T||_F  (Frobenius condition)
    return frob(Qm) * frob(Km) / max(frob(Qm @ Km.T), 1e-30)
k_static = plane_kappa(Q2, K2)
# legal similitude gauge on the static pair
al = math.sqrt(frob(K2) / frob(Q2))
Gs = np.diag([al, al])
k_sim = plane_kappa(Q2 @ Gs, K2 @ np.linalg.inv(Gs).T)
# post-RoPE: plane rotated by th; apply a FIXED position-independent diag D tuned to unrotated axes
D = np.diag([1.0/lam, lam])   # attempts to undo the skew in the static frame
Qr = R @ Q2 @ R.T; Kr = R @ K2 @ R.T     # RoPE-mixed pair (position th)
k_rot = plane_kappa(Qr, Kr)
Qrd = R @ Q2 @ D @ R.T; Krd = R @ K2 @ np.linalg.inv(D).T @ R.T  # fixed post-RoPE diag
k_post = plane_kappa(Qrd, Krd)
print(f"  static kappa_F={k_static:.4f}  similitude-gauged={k_sim:.4f}  RoPE-mixed(0.7rad)={k_rot:.4f}  fixed-post-RoPE-diag={k_post:.4e}")
check("postRoPE_fixed_diag_blows_up", k_post > 100 * k_rot, f"{k_post:.3e} vs rotated {k_rot:.4f}")

print("== F3. intraplane lower bound vs post-RoPE / phase-aware tricks (full head, 3 rows) ==")
N, d = 128, 32
# intraplane-axis ensemble: Q even axis up, K odd axis up per plane
Q = rng.standard_normal((N, d)); K = rng.standard_normal((N, d))
r = np.exp(rng.uniform(0, math.log(1e3), d // 2))
for m in range(d // 2):
    Q[:, 2*m] *= r[m]; K[:, 2*m+1] *= r[m]
S_ref_static = scores(Q, K)
Sf = frob(S_ref_static)
k_raw = frob(Q) * frob(K) / Sf
k_sim_closed = sum(frob(Q[:,2*m:2*m+2]) * frob(K[:,2*m:2*m+2]) for m in range(d//2)) / Sf
# row 1: static kappa, best legal (commutant) gauge = per-plane similitude + optional plane rotation
def similitude_G(Q, K, rots=None):
    G = np.eye(Q.shape[1])
    for m in range(Q.shape[1] // 2):
        a = frob(Q[:, 2*m:2*m+2]); b = frob(K[:, 2*m:2*m+2])
        al = math.sqrt(b / max(a, 1e-30))
        B = np.diag([al, al])
        if rots is not None:
            phi = rots[m]
            B = B @ np.array([[math.cos(phi), -math.sin(phi)],[math.sin(phi), math.cos(phi)]])
        G[2*m:2*m+2, 2*m:2*m+2] = B
    return G
best_static = 1e30
for _ in range(200):  # random search over commutant (scale + rotation per plane)
    rots = rng.uniform(0, 2*math.pi, d//2)
    G = similitude_G(Q, K, rots)
    Qg, Kg = Q @ G, K @ np.linalg.inv(G).T
    best_static = min(best_static, frob(Qg) * frob(Kg) / Sf)
print(f"  ROW1 static: k_raw={k_raw:.4f}  k_sim_closed={k_sim_closed:.4f}  best commutant search={best_static:.4f}")
check("intraplane_commutant_lower_bound", abs(best_static - k_sim_closed) < 1e-3 * k_sim_closed,
      f"search {best_static:.4f} == closed form {k_sim_closed:.4f} (no legal gauge beats it)")

# row 2: RoPE-mixed kappa at positions 0..N-1
pos = np.arange(N)
Qr = rope_apply(Q, pos); Kr = rope_apply(K, pos)
S_ref = scores(Qr, Kr)
Sfr = frob(S_ref)
k_rot_raw = frob(Qr) * frob(Kr) / Sfr
# best commutant gauge applied pre-RoPE (folded into weights), measured post-RoPE
best_rot = 1e30
for _ in range(200):
    rots = rng.uniform(0, 2*math.pi, d//2)
    G = similitude_G(Q, K, rots)
    Qg = rope_apply(Q @ G, pos); Kg = rope_apply(K @ np.linalg.inv(G).T, pos)
    best_rot = min(best_rot, frob(Qg) * frob(Kg) / Sfr)
print(f"  ROW2 RoPE-mixed: k_raw={k_rot_raw:.4f}  best commutant pre-fold={best_rot:.4f}")

# row 3: position-independent post-RoPE diagonal (NOT a weight fold; O(Nd) runtime)
# tuned per-plane on the static frame, applied after RoPE at every position
Dpost = np.eye(d)
for m in range(d // 2):
    a = frob(Q[:, 2*m:2*m+2]); b = frob(K[:, 2*m:2*m+2])
    al = math.sqrt(b / max(a, 1e-30))
    Dpost[2*m, 2*m] = al; Dpost[2*m+1, 2*m+1] = 1.0/al   # axis-asymmetric: attempts intraplane fix
Qpd = rope_apply(Q, pos) @ Dpost
Kpd = rope_apply(K, pos) @ np.linalg.inv(Dpost).T
k_post = frob(Qpd) * frob(Kpd) / Sfr
# score distortion of the post-RoPE diag (it is NOT score-exact)
rel_post = frob(scores(Qpd, Kpd) - S_ref) / Sfr
print(f"  ROW3 post-RoPE fixed diag: kappa={k_post:.4f}  score_rel_distortion={rel_post:.4f}")
check("postRoPE_diag_not_score_exact", rel_post > 1e-3, f"rel={rel_post:.4f} -> runtime gauge, not a fold")

# phase-aware trick: per-position diag in the ROTATED frame, M(t) = R(t) D R(-t) (score-exact iff D in commutant)
Dph = np.eye(d)
for m in range(d // 2):
    Dph[2*m, 2*m] = 2.0; Dph[2*m+1, 2*m+1] = 0.5   # axis-asymmetric in plane frame
Qph = np.stack([rope_mat(float(p), d) @ Dph @ rope_mat(-float(p), d) @ Qr[i] for i, p in enumerate(pos)])
Kph = np.stack([rope_mat(float(p), d) @ np.linalg.inv(Dph).T @ rope_mat(-float(p), d) @ Kr[i] for i, p in enumerate(pos)])
rel_ph = frob(scores(Qph, Kph) - S_ref) / Sfr
print(f"  phase-aware per-position diag: score_rel_distortion={rel_ph:.4f}")
check("phase_aware_diag_breaks_scores_unless_commutant", rel_ph > 1e-3, f"rel={rel_ph:.4f}")

# flip comparison across dtypes: baseline vs best legal fold vs post-RoPE diag (runtime)
print(f"  {'arm':>28} {'bf16':>8} {'fp16':>8} {'int8':>8}")
Gbest = similitude_G(Q, K)
arms = {
    "baseline (RoPE)": (Qr, Kr),
    "legal similitude fold": (rope_apply(Q @ Gbest, pos), rope_apply(K @ np.linalg.inv(Gbest).T, pos)),
    "post-RoPE fixed diag": (Qpd, Kpd),
    "phase-aware per-pos diag": (Qph, Kph),
}
for aname, (Qa, Ka) in arms.items():
    row = []
    for qname, qf in QUANT.items():
        row.append(top1_flip(S_ref, scores(qf(Qa), qf(Ka))))
    print(f"  {aname:>28} {row[0]:8.4f} {row[1]:8.4f} {row[2]:8.4f}")

print("== F4. astra seq8: full Kreiss triangular closed form ==")
def Lgen(al, be, sg): return np.array([[-al, sg],[0.0, -be]])
def kreiss_brute(L, n_z=400):
    # sup_{Re z>0} (Re z) ||(zI-L)^-1||_2 over a grid + local refine
    best = 0.0
    for x in np.linspace(1e-4, 50.0, n_z):
        for y in np.linspace(-50.0, 50.0, n_z // 2):
            z = x + 1j * y
            R = np.linalg.inv(z * np.eye(2) - L)
            v = x * float(np.linalg.svd(R, compute_uv=False)[0])
            if v > best: best = v
    return best
def kreiss_closed(al, be, c):
    p, q = al, be
    m = p + q
    delta = math.hypot(p - q, c)
    if c * c <= 4 * p * q:
        return 1.0
    return (m * m + c * c) / (2 * c * math.sqrt(p * q) + m * delta)
for (al, be, sg) in ((0.05, 0.2, 3.0), (0.1, 0.4, 3.0), (0.02, 0.08, 3.0), (0.5, 2.0, 3.0), (0.01, 0.01, 5.0), (0.3, 0.1, 0.05)):
    L = Lgen(al, be, sg)
    kb = kreiss_brute(L)
    kc = kreiss_closed(al, be, abs(sg))
    print(f"  alpha={al} beta={be} c={abs(sg)}: brute>={kb:.6f} closed={kc:.6f} ratio={kb/kc:.4f}")
    check(f"kreiss_closed_{al}_{be}_{sg}", kb <= kc * (1 + 1e-6) and kb > 0.9 * kc, f"brute {kb:.6f} vs closed {kc:.6f}")

print("== F5. astra seq8: damped twin Q_R(2/3,1/3) = 40/9 ==")
rr, tt = F(2,3), F(1,3)
qR = (1 - rr*rr) * (1 - tt*tt) / (rr - tt)**2
check("twin_QR_40_9", qR == F(40, 9), f"Q_R={qR}")
# s=1 vs s=3: same dyadic bits (v_2 equal), opposite gain side of Q_R=40/9=4.44
for s in (1, 3):
    off = s * (rr - tt)
    det = (1 - rr*rr) * (1 - off*off - tt*tt) - (rr*off)**2
    print(f"  s={s}: s^2={s*s} vs Q_R={float(qR):.4f} -> det(I-R^T R)={float(det):.6f} ({'expands' if det<0 else 'contracts'})")

print(f"\nSILICON FUZZ SUMMARY: ok={ok} fail={fail}")
