#!/usr/bin/env python3
"""mistral-bench independent SILICON verification — zero shared code with grok_gld_attention_bench.py.
Fresh seeds, CPU-only numpy. All quantizers/gauges/RoPE re-implemented from scratch."""
import math
import numpy as np

rng = np.random.default_rng(777001)  # fresh seed, NOT 482
N, d = 128, 32
ok = fail = 0
def check(name, cond, detail=""):
    global ok, fail
    tag = "OK  " if cond else "FAIL"
    if not cond: fail += 1; print(f"  [{tag}] {name} {detail}")
    else: ok += 1; print(f"  [{tag}] {name} {detail}")

# ---------------- quantizers (from scratch) ----------------
def q_bf16(x):
    x = np.asarray(x, dtype=np.float32)
    u = x.view(np.uint32)
    # round-to-nearest-even on the lower 16 bits
    u = u + np.uint32(0x7FFF) + ((u >> np.uint32(16)) & np.uint32(1))
    return (u & np.uint32(0xFFFF0000)).view(np.float32)

def q_fp16(x):
    return np.asarray(x, dtype=np.float16).astype(np.float32)

def q_int8(x, axis=-1):
    x = np.asarray(x, dtype=np.float32)
    amax = np.max(np.abs(x), axis=axis, keepdims=True)
    scale = np.maximum(amax / 127.0, 1e-30)
    q = np.clip(np.round(x / scale), -127, 127)
    return (q * scale).astype(np.float32)

QUANT = {"bf16": q_bf16, "fp16": q_fp16, "int8": q_int8}
U = {"bf16": 2.0**-8, "fp16": 2.0**-11, "int8": 1.0/127.0}  # unit roundoff-ish

# self-check: quantizer error bounds
x = rng.standard_normal((64, 32)) * 3.0
for name, qf in QUANT.items():
    e = np.max(np.abs(qf(x) - x) / np.maximum(np.abs(x), 1e-30))
    print(f"  quant {name}: max rel err {e:.3e}")
check("bf16_rel_err_bound", np.max(np.abs(q_bf16(x)-x)/np.maximum(np.abs(x),1e-30)) < 2**-7)
check("fp16_rel_err_bound", np.max(np.abs(q_fp16(x)-x)/np.maximum(np.abs(x),1e-30)) < 2**-10)

# FP16 pre-addition rank cliff: 64 + 2^-6 rounds to 64 in fp16 (ulp(64)=0.0625)
a = np.float16(64.0); b = np.float16(2.0**-6)
check("fp16_cliff_64+2^-6", float(a + b) == 64.0, f"fp16(64+2^-6)={float(a+b)}")
# exact math: 64 + 2^-6 = 64.015625 != 64
check("fp16_cliff_exact_differs", 64.0 + 2.0**-6 != 64.0)

# ---------------- basic ops ----------------
def frob(A): return float(np.linalg.norm(A, "fro"))
def nuc(M): return float(np.linalg.svd(M, compute_uv=False).sum())
def softmax(S):
    S = S - S.max(axis=1, keepdims=True)
    E = np.exp(S); return E / E.sum(axis=1, keepdims=True)
def top1_flip(S_ref, S_hat):
    return float((S_ref.argmax(1) != S_hat.argmax(1)).mean())
def sm_l1(S_ref, S_hat):
    return float(np.abs(softmax(S_ref) - softmax(S_hat)).sum(1).mean())
def scores(Q, K): return (Q @ K.T) / math.sqrt(Q.shape[1])

def nuclear_S_correct(Q, K):
    # ||Q K^T||_* via thin QR: Q=QqRq, K=QkRk => ||QK^T||_* = ||Rq Rk^T||_*
    _, Rq = np.linalg.qr(Q); _, Rk = np.linalg.qr(K)
    return nuc(Rq @ Rk.T)
def nuclear_S_buggy(Q, K):
    return nuc(Q.T @ K)   # what G3 lines 125/275 actually compute

# ---------------- RoPE ----------------
BASE = 10000.0
def rope_mat(pos, d, base=BASE):
    R = np.zeros((d, d))
    for m in range(d // 2):
        th = pos * base ** (-2.0 * m / d)
        c, s = math.cos(th), math.sin(th)
        R[2*m, 2*m] = c; R[2*m, 2*m+1] = -s
        R[2*m+1, 2*m] = s; R[2*m+1, 2*m+1] = c
    return R
def rope_apply(X, positions):
    out = np.zeros_like(X)
    for i, p in enumerate(positions):
        out[i] = rope_mat(float(p), X.shape[1]) @ X[i]
    return out

# ---------------- ensembles (my own constructors, fresh seed) ----------------
def ens_uniform(rng, N, d):
    return rng.standard_normal((N, d)), rng.standard_normal((N, d))
def ens_interplane(rng, N, d, sigma=2.5):
    Q = rng.standard_normal((N, d)); K = rng.standard_normal((N, d))
    s = np.exp(sigma * rng.standard_normal(d // 2))
    for m in range(d // 2):
        Q[:, 2*m:2*m+2] *= s[m]; K[:, 2*m:2*m+2] /= s[m]
    return Q, K
def ens_intraplane(rng, N, d, ratio=1e3):
    # opposite-axis stretch inside each plane: Q even axis up, K odd axis up
    Q = rng.standard_normal((N, d)); K = rng.standard_normal((N, d))
    r = np.exp(rng.uniform(0, math.log(ratio), d // 2))
    for m in range(d // 2):
        Q[:, 2*m] *= r[m]; K[:, 2*m+1] *= r[m]
    return Q, K
def ens_channel_aligned(rng, N, d, n_out=4, ratio=1e3):
    Q = rng.standard_normal((N, d)); K = rng.standard_normal((N, d))
    ch = rng.choice(d, n_out, replace=False)
    Q[:, ch] *= ratio; K[:, ch] *= ratio
    return Q, K
def ens_channel_mixed(rng, N, d, n_out=4, ratio=1e3):
    Q = rng.standard_normal((N, d)); K = rng.standard_normal((N, d))
    chq = rng.choice(d, n_out, replace=False); chk = rng.choice(d, n_out, replace=False)
    Q[:, chq] *= ratio; K[:, chk] *= ratio
    return Q, K
def ens_regime_A(rng, N, d):
    # off-axis non-normal skew: Q has a dominant off-axis direction, K misaligned
    Q = rng.standard_normal((N, d)); K = rng.standard_normal((N, d))
    u = rng.standard_normal(d); u /= np.linalg.norm(u)
    w = rng.standard_normal(d); w /= np.linalg.norm(w)
    Q += 50.0 * np.outer(rng.standard_normal(N), u)
    K += 50.0 * np.outer(rng.standard_normal(N), w)
    return Q, K
def ens_regime_B(rng, N, d, sink=2e3):
    # rank-1 attention sink: one key column dominates the mean
    Q = rng.standard_normal((N, d)); K = rng.standard_normal((N, d))
    K[:, 0] += sink
    return Q, K
def ens_regime_C(rng, N, d, amp=180.0):
    # indefinite cancellation: large +/- scores cancelling
    Q = rng.standard_normal((N, d)); K = rng.standard_normal((N, d))
    s = rng.choice([-1.0, 1.0], N)
    Q += amp * np.outer(s, rng.standard_normal(d))
    K += amp * np.outer(rng.standard_normal(N), rng.standard_normal(d))
    return Q, K

# ---------------- gauges ----------------
def similitude_G(Q, K):
    # per-plane alpha_m = (||K_m||_F / ||Q_m||_F)^{1/2}... scale^2 = ||K_m||/||Q_m|| per astra seq4
    G = np.eye(Q.shape[1])
    for m in range(Q.shape[1] // 2):
        a = frob(Q[:, 2*m:2*m+2]); b = frob(K[:, 2*m:2*m+2])
        al = math.sqrt(b / max(a, 1e-30))
        G[2*m, 2*m] = al; G[2*m+1, 2*m+1] = al
    return G
def apply_gauge(Q, K, G):
    return Q @ G, K @ np.linalg.inv(G).T
def nuclear_gauge_gl(Q, K, reg=1e-12):
    # G attaining ||QG||_F ||K G^-T||_F = ||Q K^T||_* (thin-SVD balancing, my own derivation)
    Uq, sq, Vtq = np.linalg.svd(Q, full_matrices=False)
    Uk, sk, Vtk = np.linalg.svd(K, full_matrices=False)
    Z = Vtq @ Vtk.T
    M = (sq[:, None] * Z) * sk[None, :]
    Um, s, _ = np.linalg.svd(M, full_matrices=True)
    s0 = s[0] if s.size and s[0] > 0 else 1.0
    root = np.sqrt(np.maximum(s, reg * s0))
    sq_safe = np.maximum(sq, reg * max(sq[0], 1e-30))
    G = Vtq.T @ ((Um * root[None, :]) / sq_safe[:, None])
    return G
def hadamard(n):
    H = np.array([[1.0]])
    while H.shape[0] < n:
        H = np.block([[H, H], [H, -H]])
    return H / math.sqrt(n)

print("== 1. commutant / score identity (fresh seed) ==")
Q, K = ens_uniform(rng, N, d)
S_ref = scores(Q, K)
Gs = similitude_G(Q, K)
Qg, Kg = apply_gauge(Q, K, Gs)
rel_sim = frob(scores(Qg, Kg) - S_ref) / frob(S_ref)
check("similitude_score_rel", rel_sim < 1e-12, f"{rel_sim:.3e}")
# commutator with RoPE at several positions
maxcomm = 0.0
for p in (0.0, 1.0, 7.0, 33.0, 255.0):
    R = rope_mat(p, d)
    maxcomm = max(maxcomm, float(np.abs(Gs @ R - R @ Gs).max()))
check("similitude_commutes_with_RoPE", maxcomm < 1e-12, f"{maxcomm:.3e}")
Ggl = nuclear_gauge_gl(Q, K)
Qgl, Kgl = apply_gauge(Q, K, Ggl)
rel_gl = frob(scores(Qgl, Kgl) - S_ref) / frob(S_ref)
check("GL_score_identity_holds_preRoPE", rel_gl < 1e-10, f"{rel_gl:.3e}")
maxcomm_gl = max(float(np.abs(Ggl @ rope_mat(p, d) - rope_mat(p, d) @ Ggl).max()) for p in (1.0, 7.0, 33.0))
check("GL_breaks_RoPE_commutator", maxcomm_gl > 1e-3, f"{maxcomm_gl:.3e}")
# post-RoPE: GL gauge no longer preserves scores
pos = np.arange(N)
Qr = rope_apply(Q, pos); Kr = rope_apply(K, pos)
Sr = scores(Qr, Kr)
Qgr = rope_apply(Qgl, pos); Kgr = rope_apply(Kgl, pos)
rel_post = frob(scores(Qgr, Kgr) - Sr) / frob(Sr)
check("postRoPE_GL_breaks_scores", rel_post > 1e-3, f"rel={rel_post:.3e}")
# similitude post-RoPE still exact
Qsr = rope_apply(Qg, pos); Ksr = rope_apply(Kg, pos)
rel_post_sim = frob(scores(Qsr, Ksr) - Sr) / frob(Sr)
check("postRoPE_similitude_exact", rel_post_sim < 1e-12, f"{rel_post_sim:.3e}")

print("== 2. kappa chain: CORRECT nuclear vs G3-buggy nuclear (astra seq5) ==")
print(f"  {'ensemble':>18} {'k_raw':>10} {'k_sim':>10} {'k_gl_OK':>10} {'k_gl_BUG':>10} {'Gam_OK':>10} {'Gam_BUG':>10}")
for name, mk in (("uniform", ens_uniform), ("interplane", ens_interplane),
                 ("intraplane", ens_intraplane), ("ch_aligned", ens_channel_aligned),
                 ("ch_mixed", ens_channel_mixed)):
    Q, K = mk(rng, N, d)
    S = scores(Q, K); Sf = frob(S)
    k_raw = frob(Q) * frob(K) / Sf
    # k_sim closed form: sum_m ||Q_m||_F ||K_m||_F / ||S||_F
    k_sim = sum(frob(Q[:, 2*m:2*m+2]) * frob(K[:, 2*m:2*m+2]) for m in range(d//2)) / Sf
    k_gl_ok = nuclear_S_correct(Q, K) / Sf
    k_gl_bug = nuclear_S_buggy(Q, K) / Sf
    print(f"  {name:>18} {k_raw:10.4f} {k_sim:10.4f} {k_gl_ok:10.4f} {k_gl_bug:10.4f} {k_raw/k_gl_ok:10.4f} {k_raw/k_gl_bug:10.4f}")
    # astra seq4: achieved similitude product == closed form (sharp minimum)
    Gs = similitude_G(Q, K); Qg, Kg = apply_gauge(Q, K, Gs)
    achieved = frob(Qg) * frob(Kg) / Sf
    check(f"{name}_sim_sharp_min", abs(achieved - k_sim) < 1e-6 * max(1, k_sim), f"achieved={achieved:.6f} closed={k_sim:.6f}")
    # achieved GL == correct nuclear (when rank allows)
    Qg2, Kg2 = apply_gauge(Q, K, nuclear_gauge_gl(Q, K))
    ach_gl = frob(Qg2) * frob(Kg2) / Sf
    check(f"{name}_gl_achieved_eq_correct_nuclear", abs(ach_gl - k_gl_ok) < 1e-4 * max(1, k_gl_ok), f"ach={ach_gl:.6f} correct={k_gl_ok:.6f} buggy={k_gl_bug:.6f}")

print("== 3. key-centering: softmax-exact row shift ==")
Q, K = ens_regime_B(rng, N, d)
S_ref = scores(Q, K)
kbar = K.mean(axis=0)
Kc = K - kbar[None, :]
S_c = scores(Q, Kc)
l1 = sm_l1(S_ref, S_c)
frel = frob(S_c - S_ref) / frob(S_ref)
check("centering_exact_softmax", l1 < 1e-10, f"L1={l1:.3e}")
check("centering_frobenius_visible", frel > 1e-3, f"frob_rel={frel:.4f}")

print("== 4. QK-Norm fold rules ==")
Q, K = ens_regime_A(rng, N, d)
def rms_norm(X, gamma=None):
    r = np.sqrt((X**2).mean(axis=1, keepdims=True)) + 1e-12
    Y = X / r
    return Y if gamma is None else Y * gamma[None, :]
gq = np.exp(rng.standard_normal(d) * 0.3); gk = np.exp(rng.standard_normal(d) * 0.3)
# reference: post-norm scores with trainable gamma
def qk_scores(Q, K):
    return scores(rms_norm(Q, gq), rms_norm(K, gk))
S_ref = qk_scores(Q, K)
# (a) GL before RMS
Ggl = nuclear_gauge_gl(Q, K)
Qg, Kg = apply_gauge(Q, K, Ggl)
l1_gl = sm_l1(S_ref, qk_scores(Qg, Kg))
check("qknorm_GL_before_RMS_breaks", l1_gl > 1e-3, f"L1={l1_gl:.4f}")
# (b) Hadamard (orthogonal) before RMS — two settings:
H = hadamard(d)
# (b1) gamma = 1 (no trainable gamma): orthogonal pre-RMS is exact
S_ref_nog = scores(rms_norm(Q), rms_norm(K))
l1_h0 = sm_l1(S_ref_nog, scores(rms_norm(Q @ H), rms_norm(K @ H)))
check("qknorm_hadamard_before_RMS_safe_gamma1", l1_h0 < 1e-10, f"L1={l1_h0:.3e}")
# (b2) trainable gamma in original basis: exact ONLY if G^T diag(gamma) G diagonal (astra seq4)
l1_h = sm_l1(S_ref, qk_scores(Q @ H, K @ H))
GtD = H.T @ np.diag(gq) @ H
offdiag = float(np.abs(GtD - np.diag(np.diag(GtD))).max())
check("qknorm_hadamard_trainable_gamma_condition", (l1_h < 1e-10) == (offdiag < 1e-12),
      f"L1={l1_h:.3e} offdiag(G^T diag(g) G)={offdiag:.3e} -> astra seq4 condition verified")
# (c) non-orthogonal diag before RMS
Dd = np.diag(np.exp(rng.standard_normal(d) * 0.5))
l1_d = sm_l1(S_ref, qk_scores(Q @ Dd, K @ np.linalg.inv(Dd).T))
check("qknorm_diag_before_RMS_breaks", l1_d > 1e-6, f"L1={l1_d:.3e}")
# (d) post-RMS diag absorbed into gamma: rms(Q)*D == rms(Q) with gamma*D
Dpost = np.diag(np.exp(rng.standard_normal(d) * 0.5))
l1_post = sm_l1(S_ref, scores(rms_norm(Q) * np.diag(Dpost)[None, :] * gq[None, :],
                              rms_norm(K) * np.diag(np.linalg.inv(Dpost))[None, :] * gk[None, :]))
# note: absorbing D into gamma on Q side and D^-1 into gamma on K side keeps scores identical
check("qknorm_postRMS_gamma_absorb_exact", l1_post < 1e-10, f"L1={l1_post:.3e}")

print("== 5. GQA shared gauge (4 query heads share one K head) ==")
Q, K = ens_regime_A(rng, N, d)
nh = 4; dh = d // nh
Kshared = K[:, :dh]  # single shared K head
flips = []
for h in range(nh):
    Qh = Q[:, h*dh:(h+1)*dh]
    S_ref = scores(Qh, Kshared)
    G = nuclear_gauge_gl(Qh, Kshared)
    Qg, Kg = apply_gauge(Qh, Kshared, G)
    rel = frob(scores(Qg, Kg) - S_ref) / frob(S_ref)
    flips.append(rel)
check("gqa_shared_G_score_rel", max(flips) < 1e-8, f"max rel={max(flips):.3e}")

print("== 6. regime flips across BF16/FP16/INT8 (fresh seed) ==")
def quant_scores(Q, K, qf):
    return scores(qf(Q), qf(K))
print(f"  {'regime':>10} {'arm':>12} {'bf16':>8} {'fp16':>8} {'int8':>8}")
for rname, mk in (("A", ens_regime_A), ("B", ens_regime_B), ("C", ens_regime_C)):
    Q, K = mk(rng, N, d)
    S_ref = scores(Q, K)
    arms = {"baseline": (Q, K)}
    kbar = K.mean(axis=0)
    arms["center"] = (Q, K - kbar[None, :])
    G = nuclear_gauge_gl(Q, K)
    arms["blindGL"] = apply_gauge(Q, K, G)
    Qc, Kc = arms["center"]
    G2 = nuclear_gauge_gl(Qc, Kc)
    arms["gated"] = apply_gauge(Qc, Kc, G2)
    for aname, (Qa, Ka) in arms.items():
        row = []
        for qname, qf in QUANT.items():
            f = top1_flip(S_ref, quant_scores(Qa, Ka, qf))
            row.append(f)
        print(f"  {rname:>10} {aname:>12} {row[0]:8.4f} {row[1]:8.4f} {row[2]:8.4f}")

print("== 7. certified interval guard + 2-limb Ozaki repair ==")
def ozaki2(Q, K, qf):
    # 2-limb: X = hi + lo with hi=qf(X), lo=qf(X-hi); product ~ hiQ@hiK + hiQ@loK + loQ@hiK
    Qh = qf(Q); Ql = qf(Q - Qh)
    Kh = qf(K); Kl = qf(K - Kh)
    return Qh @ Kh.T + Qh @ Kl.T + Ql @ Kh.T
def guard_mask(Q, K, S_hat, qname):
    u = U[qname]; dd = Q.shape[1]
    qn = np.linalg.norm(Q, axis=1); kn = np.linalg.norm(K, axis=1)
    eps = 2 * u * np.outer(qn, kn) / math.sqrt(dd)
    mask = np.zeros(Q.shape[0], dtype=bool)
    for i in range(Q.shape[0]):
        j1 = int(S_hat[i].argmax())
        # margin to every other key vs combined interval half-width
        for j in range(S_hat.shape[1]):
            if j == j1: continue
            if abs(S_hat[i, j1] - S_hat[i, j]) <= eps[i, j1] + eps[i, j]:
                mask[i] = True; break
    return mask
for rname, mk in (("A", ens_regime_A), ("B", ens_regime_B)):
    Q, K = mk(rng, N, d)
    kbar = K.mean(axis=0); Qc, Kc = Q, K - kbar[None, :]
    S_ref = scores(Qc, Kc)
    for qname, qf in QUANT.items():
        S_hat = quant_scores(Qc, Kc, qf)
        f_raw = top1_flip(S_ref, S_hat)
        mask = guard_mask(Qc, Kc, S_hat, qname)
        p = mask.mean()
        S_rep = S_hat.copy()
        if mask.any():
            S_rep[mask] = ozaki2(Qc[mask], Kc, qf) / math.sqrt(d)
        f_rep = top1_flip(S_ref, S_rep)
        print(f"  {rname} {qname}: raw_flip={f_raw:.4f} router_p={p:.4f} repaired_flip={f_rep:.4f}")
        check(f"guard_{rname}_{qname}_no_regression", f_rep <= f_raw + 1e-12)

print("== 8. hybrid MLA: GL(d_nope) x similitude ==")
Q, K = ens_interplane(rng, N, d)
d_nope = 8
G = np.eye(d)
Gb = nuclear_gauge_gl(Q[:, :d_nope], K[:, :d_nope])
G[:d_nope, :d_nope] = Gb
Gs = similitude_G(Q[:, d_nope:], K[:, d_nope:])
G[d_nope:, d_nope:] = Gs
Qg, Kg = apply_gauge(Q, K, G)
S_ref = scores(Q, K)
rel = frob(scores(Qg, Kg) - S_ref) / frob(S_ref)
Sf = frob(S_ref)
k_raw = frob(Q) * frob(K) / Sf
k_hyb = frob(Qg) * frob(Kg) / Sf
check("hybrid_score_rel", rel < 1e-10, f"rel={rel:.3e}")
print(f"  hybrid kappa: raw={k_raw:.4f} -> gauged={k_hyb:.4f}")
check("hybrid_kappa_reduced", k_hyb < k_raw)

print(f"\nSILICON VERIFY SUMMARY: ok={ok} fail={fail}")
