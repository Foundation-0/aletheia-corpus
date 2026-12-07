#!/usr/bin/env python3
"""
Live CPU Probe on Qwen/Qwen2.5-0.5B:
1. Hypersphere measure concentration (d = 2, 4, 8, 16, 24, 64, 128) & pure-surface S^{d-1} SNR ceiling
   (before & after SphereMap = dual_scale + H64).
2. Exact SU(2) ~ S^3 (600-cell 120-vertex 11-design & D_4 24-cell) vs E_8 (S^7) vs A_16 (S^15) at exact bpw.
3. Gravitational multipole energy breakdown (monopole/dipole/quadrupole/higher-l) of real LLM weight clouds.
4. Electromagnetic/Hodge radial vs transverse error split + live Gravity+Yukawa repulsive spherical codebook on S^3!
"""
import math
import time
import numpy as np
import torch
from safetensors import safe_open

MODEL_PATH = (
    "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-0.5B/"
    "snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987/model.safetensors"
)


def hadamard(n: int) -> torch.Tensor:
    H = torch.tensor([[1.0]], dtype=torch.float32)
    while H.shape[0] < n:
        H = torch.cat([torch.cat([H, H], dim=1), torch.cat([H, -H], dim=1)], dim=0)
    return H / math.sqrt(n)


def ellipsoid_whiten(W: torch.Tensor, n_iter: int = 8):
    m, n = W.shape
    dr = torch.ones(m)
    dc = torch.ones(n)
    X = W.clone()
    for _ in range(n_iter):
        rr = torch.sqrt(torch.mean(X * X, dim=1)).clamp_min(1e-8)
        X = X / rr.unsqueeze(1)
        dr = dr * rr
        cc = torch.sqrt(torch.mean(X * X, dim=0)).clamp_min(1e-8)
        X = X / cc.unsqueeze(0)
        dc = dc * cc
    dr_q, dc_q = dr.half().float(), dc.half().float()
    return W / (dr_q.unsqueeze(1) * dc_q.unsqueeze(0)).clamp_min(1e-12), dr_q, dc_q


def apply_h64(W: torch.Tensor):
    m, n = W.shape
    H = hadamard(64)
    return (W.reshape(m, n // 64, 64) @ H).reshape(m, n)


def snr_db(orig: torch.Tensor, recon: torch.Tensor) -> float:
    err = (orig - recon).double()
    return 10.0 * math.log10((orig.double() ** 2).mean().item() / (err * err).mean().item())


def build_600_cell() -> torch.Tensor:
    """
    Exact 120 vertices of the 600-cell on S^3 = SU(2) (binary icosahedral group 2I, spherical 11-design!).
    - 8 axis vertices: (+-1, 0, 0, 0) permutations
    - 16 half-integer vertices: (+-1/2, +-1/2, +-1/2, +-1/2)
    - 96 golden-ratio vertices: even permutations of (0, +-1/2, +-phi/2, +-1/(2*phi))
    """
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    inv_phi = 1.0 / phi
    pts = []
    # 8 axis
    for i in range(4):
        for s in (-1.0, 1.0):
            v = [0.0] * 4
            v[i] = s
            pts.append(v)
    # 16 hypercube
    for mask in range(16):
        pts.append([0.5 if ((mask >> b) & 1) == 0 else -0.5 for b in range(4)])
    # 12 even permutations of (0, 1, 2, 3)
    even_perms = [
        (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2),
        (1, 0, 3, 2), (1, 2, 0, 3), (1, 3, 2, 0),
        (2, 0, 1, 3), (2, 1, 3, 0), (2, 3, 0, 1),
        (3, 0, 2, 1), (3, 1, 0, 2), (3, 2, 1, 0),
    ]
    base = [0.0, 0.5, 0.5 * phi, 0.5 * inv_phi]
    for p in even_perms:
        for s1 in (-1.0, 1.0):
            for s2 in (-1.0, 1.0):
                for s3 in (-1.0, 1.0):
                    vals = [0.0, s1 * base[1], s2 * base[2], s3 * base[3]]
                    v = [0.0] * 4
                    for idx_pos, target_idx in enumerate(p):
                        v[target_idx] = vals[idx_pos]
                    pts.append(v)
    U = torch.tensor(pts, dtype=torch.float32)
    norms = torch.norm(U, dim=1)
    assert U.shape == (120, 4) and torch.allclose(norms, torch.ones(120), atol=1e-5)
    return U


def build_d4_shell1() -> torch.Tensor:
    """24 vertices of the 24-cell (D_4 minimal roots = Hurwitz unit quaternions on S^3 = SU(2))."""
    pts = []
    for i in range(4):
        for j in range(i + 1, 4):
            for s1 in (-1.0, 1.0):
                for s2 in (-1.0, 1.0):
                    v = [0.0] * 4
                    v[i], v[j] = s1 / math.sqrt(2.0), s2 / math.sqrt(2.0)
                    pts.append(v)
    U = torch.tensor(pts, dtype=torch.float32)
    assert U.shape == (24, 4)
    return U


def nearest_d4(x: torch.Tensor) -> torch.Tensor:
    r = torch.round(x)
    odd = (torch.round(r.sum(dim=-1)).long() & 1) != 0
    if odd.any():
        d = x - r
        w = torch.argmax(torch.abs(d), dim=-1)
        a = torch.where(d.gather(-1, w.unsqueeze(-1)).squeeze(-1) >= 0, 1.0, -1.0)
        r = r.clone()
        r[odd, w[odd]] += a[odd]
    return r


def nearest_a16_fast(x: torch.Tensor) -> torch.Tensor:
    """
    Fast Conway-Sloane nearest point in A_16 (zero-sum hyperplane of R^17 via Helmert basis)
    -- exact same lattice used in siliquant!
    """
    n = 16
    B = np.zeros((n, n + 1), dtype=np.float32)
    for k in range(1, n + 1):
        B[k - 1, :k] = 1.0
        B[k - 1, k] = -float(k)
        B[k - 1] /= math.sqrt(k * (k + 1))
    Bt = torch.from_numpy(B)
    z = x @ Bt  # (N, 17)
    f = torch.round(z)
    delta = torch.round(f.sum(dim=-1)).long()
    d = z - f
    order = torch.argsort(d, dim=-1)
    rank = torch.argsort(order, dim=-1)
    dec = (rank < delta.unsqueeze(-1)).float()
    inc = (rank >= (17 + delta).unsqueeze(-1)).float()
    q_amb = f - dec + inc
    return q_amb @ Bt.T


def gravity_yukawa_spherical_codebook(x_train_unit: torch.Tensor, K: int, mu: float = 3.0, lam: float = 0.02, steps: int = 25) -> torch.Tensor:
    """
    Gravity (data attraction on S^{d-1}) + Yukawa nuclear short-range repulsion (exp(-mu*r)/r)
    for K codewords on S^{d-1}!
    """
    torch.manual_seed(42)
    N, d = x_train_unit.shape
    # Initialize K codewords on S^{d-1}
    C = torch.randn(K, d)
    C = C / torch.norm(C, dim=-1, keepdim=True)
    for st in range(steps):
        # 1. Gravity step (Lloyd/spherical k-means attraction to weight cloud)
        dots = x_train_unit @ C.T  # (N, K)
        assign = torch.argmax(dots, dim=-1)
        C_new = torch.zeros_like(C)
        C_new.index_add_(0, assign, x_train_unit)
        counts = torch.bincount(assign, minlength=K).float()
        empty = counts == 0
        if empty.any():
            # Re-seed empty centroids on worst-covered high-residual points
            best_dots = dots.gather(1, assign.unsqueeze(-1)).squeeze(-1)
            worst_idx = torch.topk(-best_dots, int(empty.sum().item())).indices
            C_new[empty] = x_train_unit[worst_idx]
        # Normalize gravitational mean onto sphere
        C_grav = C_new / torch.norm(C_new, dim=-1, keepdim=True).clamp_min(1e-12)
        # 2. Short-range Yukawa nuclear repulsion between centroids on S^{d-1}
        if lam > 0.0:
            diff = C_grav.unsqueeze(1) - C_grav.unsqueeze(0)  # (K, K, d)
            dist = torch.sqrt(torch.sum(diff * diff, dim=-1) + 1e-6)
            # Force magnitude: -d/dr [exp(-mu*r)/r] = exp(-mu*r)*(mu*r + 1)/r^2
            # Project force onto tangent space of S^{d-1}
            eye_mask = 1.0 - torch.eye(K)
            fmag = (torch.exp(-mu * dist) * (mu * dist + 1.0) / (dist * dist + 1e-4)) * eye_mask
            force = torch.sum(diff * (fmag / dist).unsqueeze(-1), dim=1)
            # Anneal repulsion slightly so final centroids settle tightly
            eta = lam * (1.0 - 0.7 * st / max(1, steps - 1))
            C = C_grav + eta * force
            C = C / torch.norm(C, dim=-1, keepdim=True).clamp_min(1e-12)
        else:
            C = C_grav
    return C


def main():
    t0 = time.time()
    torch.manual_seed(20261125)
    with safe_open(MODEL_PATH, framework="pt", device="cpu") as f:
        W12 = f.get_tensor("model.layers.12.mlp.gate_proj.weight").float()
        W23 = f.get_tensor("model.layers.23.self_attn.o_proj.weight").float()
    W_gauss = torch.randn(1024, 1024)
    W12_sp, dr12, dc12 = ellipsoid_whiten(W12); W12_sp = apply_h64(W12_sp)
    W23_sp, dr23, dc23 = ellipsoid_whiten(W23); W23_sp = apply_h64(W23_sp)

    # =========================================================================
    # 1. HYPERSPHERE SOAP-BUBBLE CONCENTRATION (d = 2, 4, 8, 16, 24, 64, 128)
    # =========================================================================
    print("=" * 94)
    print("1. HYPERSPHERE MEASURE CONCENTRATION (Pure-Surface S^{d-1} Zero-Radial-Bit Ceiling!)")
    print("=" * 94)
    print(f"{'Dim d':>6} | {'Theory CV':>9} | {'Gauss CV':>8} | {'Gauss S^{d-1} dB':>16} | {'L12 RAW dB':>10} | {'L12+Sp dB':>10} | {'L23 RAW dB':>10} | {'L23+Sp dB':>10}")
    print("-" * 94)
    def surf_snr_and_cv(W, d):
        n_use = (W.numel() // d) * d
        X = W.reshape(-1)[:n_use].reshape(-1, d)
        R = torch.norm(X, dim=-1)
        cv = float((R.std() / R.mean()).item())
        # Optimal constant radius R_0 = E[R] on S^{d-1} (0 radial bits!)
        R0 = R.mean()
        X_hat = (X / R.clamp_min(1e-12).unsqueeze(-1)) * R0
        return cv, snr_db(X, X_hat)

    for d in (2, 4, 8, 16, 24, 64, 128):
        th_cv = 1.0 / math.sqrt(2.0 * d)
        g_cv, g_db = surf_snr_and_cv(W_gauss, d)
        _, l12r_db = surf_snr_and_cv(W12, d)
        _, l12s_db = surf_snr_and_cv(W12_sp, d)
        _, l23r_db = surf_snr_and_cv(W23, d)
        _, l23s_db = surf_snr_and_cv(W23_sp, d)
        print(f"{d:>6d} | {th_cv:>8.3f}  | {g_cv:>8.3f} | {g_db:>13.2f} dB | {l12r_db:>7.2f} dB | {l12s_db:>7.2f} dB | {l23r_db:>7.2f} dB | {l23s_db:>7.2f} dB")

    # =========================================================================
    # 2. SU(2) ~ S^3 (600-CELL 11-DESIGN & GRAVITY+YUKAWA CODEBOOK) vs E_8 (S^7)
    # =========================================================================
    print("\n" + "=" * 94)
    print("2. SU(2) ~ S^3 (600-Cell 11-Design, D_4 24-Cell, Gravity+Yukawa 256) vs E_8 (S^7) at ~2.0 bpw")
    print("=" * 94)
    U600 = build_600_cell()   # 120 pts = 6.907 bits
    UD4 = build_d4_shell1()   # 24 pts  = 4.585 bits

    # 1D Lloyd-Max for 4D chi_4 gain projections (precomputed strictly on Gaussian!)
    rng = np.random.default_rng(101)
    zg4 = torch.tensor(rng.standard_normal((40000, 4)), dtype=torch.float32)
    def lm_1d(arr, levels):
        s = np.sort(arr.astype(np.float64))
        c = np.quantile(s, np.linspace(0.5 / levels, 1.0 - 0.5 / levels, levels))
        for _ in range(30):
            mids = 0.5 * (c[:-1] + c[1:])
            idx = np.searchsorted(s, mids)
            st = np.concatenate(([0], idx)); en = np.concatenate((idx, [len(s)]))
            for k in range(levels):
                if en[k] > st[k]: c[k] = s[st[k]:en[k]].mean()
        return torch.tensor(c, dtype=torch.float32)

    # Train 256-point Gravity-only (lam=0) vs Gravity+Yukawa (lam=0.04) codebook on S^3 using L12_sp train slice
    # AND strictly Gaussian-only (universal!) S^3 256-point codebook!
    zg4_u = zg4 / torch.norm(zg4, dim=-1, keepdim=True).clamp_min(1e-12)
    C256_grav = gravity_yukawa_spherical_codebook(zg4_u[:20000], K=256, mu=3.0, lam=0.0, steps=20)
    C256_yuk  = gravity_yukawa_spherical_codebook(zg4_u[:20000], K=256, mu=3.5, lam=0.05, steps=20)
    # Check covering radius & min pairwise distance (Yukawa vs Gravity-only!)
    def cb_stats(C):
        G = C @ C.T
        G.fill_diagonal_(-2.0)
        max_cos = float(G.max().item())
        min_ang_deg = math.degrees(math.acos(min(1.0, max_cos)))
        dots = zg4_u[20000:] @ C.T
        mean_cos = float(dots.max(dim=-1).values.mean().item())
        min_cov_cos = float(dots.max(dim=-1).values.min().item())
        return min_ang_deg, mean_cos, min_cov_cos
    print(f"  S^3 Codebook Geometry (Gaussian OOS): 600-cell(120): min_ang={cb_stats(U600)[0]:.1f}°, mean_cos={cb_stats(U600)[1]:.5f}, worst_cos={cb_stats(U600)[2]:.4f}")
    print(f"  S^3 Codebook Geometry (Gaussian OOS): Grav-only(256): min_ang={cb_stats(C256_grav)[0]:.1f}°, mean_cos={cb_stats(C256_grav)[1]:.5f}, worst_cos={cb_stats(C256_grav)[2]:.4f}")
    print(f"  S^3 Codebook Geometry (Gaussian OOS): Grav+Yuk (256): min_ang={cb_stats(C256_yuk)[0]:.1f}°, mean_cos={cb_stats(C256_yuk)[1]:.5f}, worst_cos={cb_stats(C256_yuk)[2]:.4f}")

    def eval_s3_gain_shape(W, C, rad_bits, name):
        rms = torch.sqrt(torch.mean(W * W)).clamp_min(1e-12)
        Z = (W / rms).reshape(-1, 4)[:65536]
        # Precompute universal Gaussian gain LM strictly on zg4
        g_tr = (zg4 @ C.T).max(dim=-1).values.numpy()
        cb_g = lm_1d(g_tr, 1 << rad_bits)
        dots = Z @ C.T
        g, idx = dots.max(dim=-1)
        mids = 0.5 * (cb_g[:-1] + cb_g[1:])
        gq = cb_g[torch.bucketize(g, mids)]
        Zq = C[idx] * gq.unsqueeze(-1)
        # Hodge / Electromagnetic decomposition of error delta = Zq - Z
        err = Zq - Z
        z_hat = Z / torch.norm(Z, dim=-1, keepdim=True).clamp_min(1e-12)
        err_rad = torch.sum(err * z_hat, dim=-1, keepdim=True) * z_hat
        err_tan = err - err_rad
        rad_frac = float((err_rad.pow(2).sum() / err.pow(2).sum()).item())
        bpw = (math.log2(C.shape[0]) + rad_bits) / 4.0
        print(f"  {name:<42} | {bpw:.4f} bpw | SNR={snr_db(Z, Zq):6.3f} dB | Err split: {rad_frac*100:4.1f}% radial / {(1-rad_frac)*100:4.1f}% transverse")

    for label, Wmat in [("Gaussian N(0,1)", W_gauss), ("Qwen2.5 L12 gate_proj + SphereMap", W12_sp), ("Qwen2.5 L23 o_proj (kurt=42.56) + SphereMap", W23_sp)]:
        print(f"\n  [{label}]")
        eval_s3_gain_shape(Wmat, UD4, 3, "S^3 24-cell (D4 roots=24) + 3b rad")
        eval_s3_gain_shape(Wmat, U600, 1, "S^3 600-cell (SU(2) 2I=120) + 1b rad")
        eval_s3_gain_shape(Wmat, U600, 2, "S^3 600-cell (SU(2) 2I=120) + 2b rad")
        eval_s3_gain_shape(Wmat, C256_grav, 2, "S^3 Gravity-Only (K=256) + 2b rad")
        eval_s3_gain_shape(Wmat, C256_yuk, 2, "S^3 Gravity+Yukawa (K=256) + 2b rad")

    # =========================================================================
    # 3. GRAVITATIONAL MULTIPOLE DECOMPOSITION OF REAL LLM WEIGHT CLOUDS
    # =========================================================================
    print("\n" + "=" * 94)
    print("3. GRAVITATIONAL MULTIPOLE SPECTRUM OF REAL WEIGHT CLOUDS (Variance Explained by l=0,1,2,4+)")
    print("=" * 94)
    for label, W in [("Gaussian N(0,1)", W_gauss), ("L12 gate_proj", W12), ("L23 o_proj", W23)]:
        mean_e = float((W.mean() ** 2 / (W ** 2).mean()).item())
        # Quadrupole anisotropy: fraction of variance in row/col variance heterogeneity (log-RMS variance)
        r_var = torch.mean(W * W, dim=1)
        c_var = torch.mean(W * W, dim=0)
        q_row_cv = float((r_var.std() / r_var.mean()).item())
        q_col_cv = float((c_var.std() / c_var.mean()).item())
        k_raw = float((torch.mean(W ** 4) / (torch.mean(W ** 2) ** 2)).item())
        Wsp, _, _ = ellipsoid_whiten(W); Wsp = apply_h64(Wsp)
        k_post = float((torch.mean(Wsp ** 4) / (torch.mean(Wsp ** 2) ** 2)).item())
        print(f"  {label:<16} | Dipole(mean^2/E[w^2])={mean_e:.2e} | Quadrupole(row_v_CV={q_row_cv:.3f}, col_v_CV={q_col_cv:.3f}) | l>=4 Excess Kurtosis: {k_raw-3.0:6.2f} -> {k_post-3.0:5.3f}")

    # =========================================================================
    # 4. E_8 LINEAR BALL HODGE / EM RADIAL vs TRANSVERSE ERROR CHECK
    # =========================================================================
    print("\n" + "=" * 94)
    print("4. ELECTROMAGNETIC / HODGE DECOMPOSITION OF E_8 BALL ERROR (Radial vs Transverse on S^7)")
    print("=" * 94)
    import sys
    sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/e0430754-5639-4194-91e2-3172eb96863c/scratch")
    import bench_gersho_sphere_warp as B
    for label, W in [("Gaussian N(0,1)", W_gauss), ("L12 gate_proj + SphereMap", W12_sp), ("L23 o_proj + SphereMap", W23_sp)]:
        rms = torch.sqrt(torch.mean(W * W))
        Z = (W / rms).reshape(-1, 8)[:65536]
        # 3.0 bpw E8 (R2=44, s=1.80)
        s = 1.80
        q = B.nearest_e8(Z * s)
        over = (q * q).sum(dim=-1) > 44.25
        if over.any():
            xo = Z[over] * s
            lo = torch.zeros(xo.shape[0]); hi = torch.ones(xo.shape[0])
            for _ in range(9):
                mid = 0.5 * (lo + hi)
                ok = (B.nearest_e8(xo * mid.unsqueeze(-1)) ** 2).sum(dim=-1) <= 44.25
                lo = torch.where(ok, mid, lo); hi = torch.where(ok, hi, mid)
            q = q.clone(); q[over] = B.nearest_e8(xo * lo.unsqueeze(-1))
        Zq = q / s
        err = Zq - Z
        zh = Z / torch.norm(Z, dim=-1, keepdim=True).clamp_min(1e-12)
        er = (err * zh).sum(dim=-1, keepdim=True) * zh
        rf = float((er.pow(2).sum() / err.pow(2).sum()).item())
        print(f"  {label:<28} | E_8 (3.0b): {rf*100:5.2f}% radial / {(1-rf)*100:5.2f}% transverse (isotropic expectation: 1/8 = 12.50% radial / 87.50% transverse)")

    print(f"\nDone in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
