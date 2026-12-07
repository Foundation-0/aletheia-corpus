#!/usr/bin/env python3
"""
Exact-BPW Apples-to-Apples Benchmark on Live Qwen/Qwen2.5-0.5B Weights:
Testing Paradigm 1 (Pi-Multiple Phase / Spherical-Shell Quantization)
+ Paradigm 2 (Deformed-Sphere / Ellipsoid Inversion D_r^{-1} W D_c^{-1} + Hadamard)
against Cartesian Uniform, Cartesian Lloyd-Max, and Siliquant-style E8 Multi-Shell Ball.

Strict CS-08 anti-leakage:
  - ZERO hidden per-block scales!
  - Every scale bit (global scalar or Sinkhorn D_r, D_c FP16 row/col radii) is counted in exact_bpw.
  - Pure CPU execution (zero GPU contention).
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
        H = torch.cat(
            [torch.cat([H, H], dim=1), torch.cat([H, -H], dim=1)],
            dim=0,
        )
    return H / math.sqrt(n)


def snr_db(orig: torch.Tensor, recon: torch.Tensor) -> float:
    err = (orig - recon).double()
    mse = (err * err).mean().item()
    sig = (orig.double() * orig.double()).mean().item()
    if mse <= 0.0:
        return 999.0
    return 10.0 * math.log10(sig / mse)


def lloyd_max_1d(samples: np.ndarray, n_levels: int, n_iter: int = 40) -> np.ndarray:
    """Exact 1D Lloyd-Max centroids via k-means/conditional-expectation on samples."""
    qs = np.linspace(0.5 / n_levels, 1.0 - 0.5 / n_levels, n_levels)
    c = np.quantile(samples, qs).astype(np.float64)
    s = np.sort(samples.astype(np.float64))
    for _ in range(n_iter):
        mids = 0.5 * (c[:-1] + c[1:])
        idx = np.searchsorted(s, mids)
        starts = np.concatenate(([0], idx))
        ends = np.concatenate((idx, [len(s)]))
        new_c = c.copy()
        for k in range(n_levels):
            if ends[k] > starts[k]:
                new_c[k] = s[starts[k]:ends[k]].mean()
        if np.max(np.abs(new_c - c)) < 1e-9:
            break
        c = new_c
    return c


# Precompute exact theoretical 1D Lloyd-Max codebooks for standard N(0,1), Rayleigh(1) (2D radius),
# and Chi_8 (8D radius, E[r^2]=8 -> normalized to unit RMS per coord so E[r^2]=8).
RNG = np.random.default_rng(20261125)
_G_SAMPLES = RNG.standard_normal(500_000)
_RAY_SAMPLES = np.sqrt(RNG.standard_normal(400_000) ** 2 + RNG.standard_normal(400_000) ** 2)
_CHI8_SAMPLES = np.sqrt(np.sum(RNG.standard_normal((300_000, 8)) ** 2, axis=1))

LM_GAUSS = {b: torch.tensor(lloyd_max_1d(_G_SAMPLES, 1 << b), dtype=torch.float32) for b in (1, 2, 3, 4)}
LM_RAY = {b: torch.tensor(lloyd_max_1d(_RAY_SAMPLES, 1 << b), dtype=torch.float32) for b in (1, 2, 3, 4)}
LM_CHI8 = {b: torch.tensor(lloyd_max_1d(_CHI8_SAMPLES, 1 << b), dtype=torch.float32) for b in (1, 2, 3, 4, 5, 6, 7, 8)}


def quant_1d_codebook(x: torch.Tensor, cb: torch.Tensor) -> torch.Tensor:
    """Nearest-centroid 1D quantization using sorted codebook."""
    mids = 0.5 * (cb[:-1] + cb[1:])
    idx = torch.bucketize(x, mids)
    return cb[idx]


def quant_cartesian_uniform(w: torch.Tensor, bits: int) -> torch.Tensor:
    """Exact global-RMS Cartesian uniform quantizer with optimal clipping alpha for N(0,1)."""
    rms = torch.sqrt(torch.mean(w * w)).clamp_min(1e-12)
    z = w / rms
    # Standard optimal uniform Gaussian step sizes (Max 1960)
    delta_map = {2: 0.9957, 3: 0.5860, 4: 0.3352}
    L = 1 << bits
    delta = delta_map[bits]
    # Mid-riser levels: (k - (L-1)/2) * delta
    levels = (torch.arange(L, dtype=torch.float32) - 0.5 * (L - 1)) * delta
    zq = quant_1d_codebook(z, levels)
    return zq * rms


def quant_cartesian_lloyd_max(w: torch.Tensor, bits: int) -> torch.Tensor:
    rms = torch.sqrt(torch.mean(w * w)).clamp_min(1e-12)
    z = w / rms
    zq = quant_1d_codebook(z, LM_GAUSS[bits])
    return zq * rms


def quant_2d_polar_pi(w: torch.Tensor, ang_bits: int, rad_bits: int) -> torch.Tensor:
    """
    2D Polar S^1 x R_+ with pure Pi-multiple angles:
      theta_k = -pi + (k + 0.5) * (2*pi / 2^ang_bits),  exact rational multiples of pi!
      radius r quantized with Rayleigh Lloyd-Max (rad_bits).
    Exact bpw = (ang_bits + rad_bits) / 2. Zero per-block scale!
    """
    orig_shape = w.shape
    flat = w.reshape(-1)
    rms = torch.sqrt(torch.mean(flat * flat)).clamp_min(1e-12)
    z = (flat / rms).reshape(-1, 2)
    x0, x1 = z[:, 0], z[:, 1]
    r = torch.sqrt(x0 * x0 + x1 * x1)
    theta = torch.atan2(x1, x0)  # in [-pi, pi]

    M = 1 << ang_bits
    step = (2.0 * math.pi) / M
    # Map [-pi, pi] to bin 0..M-1
    k = torch.floor((theta + math.pi) / step).long().clamp(0, M - 1)
    theta_q = -math.pi + (k.float() + 0.5) * step

    # Conditional MMSE radial shrinkage for angular quantization error: E[cos(dtheta)] = sinc(1/M)
    # Wait: E[r * cos(dtheta) | r, bin] = r * (sin(pi/M) / (pi/M))!
    ang_shrink = math.sin(math.pi / M) / (math.pi / M)
    rq = quant_1d_codebook(r, LM_RAY[rad_bits]) * ang_shrink

    zq = torch.stack([rq * torch.cos(theta_q), rq * torch.sin(theta_q)], dim=1)
    return (zq.reshape(orig_shape)) * rms


def quant_clifford_torus_8d(w: torch.Tensor, ang_bits: int, dir_bits: int, rad_bits: int) -> torch.Tensor:
    """
    8D Clifford Torus / Polyspherical Factorization of S^7:
      x in R^8 -> 4 complex pairs z_j = r_j * exp(i * theta_j), j=0..3
      - 4 uniform Pi-multiple phases theta_j in (-pi, pi] (ang_bits each -> 4*ang_bits)
      - 4 positive pair-radii (r_0, r_1, r_2, r_3) = R * u, where R = ||x||_2 (rad_bits via Chi_8 LM)
        and u in S^3_+ (positive orthant of S^3, quantized with Dirichlet/k-means or simple sub-angles).
      Wait: even simpler & exact Pi-multiples on S^3_+!
      u = (cos a cos b, cos a sin b, sin a cos c, sin a sin c) with a,b,c in [0, pi/2]!!
      Wait: for isotropic Gaussian, r_j^2 ~ Exp(1/2), so:
        p = (r0^2 + r1^2) / R^2 ~ Beta(2, 2)  (sin^2 a, cos^2 a)
        q1 = r0^2 / (r0^2 + r1^2) ~ Uniform(0, 1)  (EXACTLY uniform!! Because Exp(1)/(Exp(1)+Exp(1)) ~ U(0,1)!)
        q2 = r2^2 / (r2^2 + r3^2) ~ Uniform(0, 1)  (EXACTLY uniform!!)
      OH!! That's an EXACT analytical miracle of 8D = C^4:
        r0^2/(r0^2+r1^2) and r2^2/(r2^2+r3^2) are LITERALLY UNIFORM(0,1)!!
      Here dir_bits = bits for each of (a, q1, q2) -> 3*dir_bits, total bits = 4*ang_bits + 3*dir_bits + rad_bits.
    """
    orig_shape = w.shape
    flat = w.reshape(-1)
    rms = torch.sqrt(torch.mean(flat * flat)).clamp_min(1e-12)
    z = (flat / rms).reshape(-1, 4, 2)
    r = torch.sqrt(z[:, :, 0] ** 2 + z[:, :, 1] ** 2)  # (N, 4)
    theta = torch.atan2(z[:, :, 1], z[:, :, 0])        # (N, 4)

    # 1. Quantize 4 Pi-multiple phases uniformly
    M = 1 << ang_bits
    step = (2.0 * math.pi) / M
    k = torch.floor((theta + math.pi) / step).long().clamp(0, M - 1)
    theta_q = -math.pi + (k.float() + 0.5) * step
    ang_shrink = math.sin(math.pi / M) / (math.pi / M)

    # 2. Exact Hopf-pair power ratios on S^3_+
    r2 = r * r
    s01 = (r2[:, 0] + r2[:, 1]).clamp_min(1e-12)
    s23 = (r2[:, 2] + r2[:, 3]).clamp_min(1e-12)
    R2 = (s01 + s23).clamp_min(1e-12)
    R = torch.sqrt(R2)

    p = (s01 / R2).clamp(0.0, 1.0)    # Beta(2, 2)
    q1 = (r2[:, 0] / s01).clamp(0.0, 1.0)  # Exact Uniform(0, 1)
    q2 = (r2[:, 2] / s23).clamp(0.0, 1.0)  # Exact Uniform(0, 1)

    # Quantize p, q1, q2 with uniform levels on [0,1] (or Beta(2,2) quantiles for p)
    K = 1 << dir_bits
    # For q1, q2 ~ U(0,1), optimal for sqrt(q) in L2: use midpoint bins in u = (2/pi)*arcsin(sqrt(q)) or uniform q
    # Wait: (sqrt(q), sqrt(1-q)) = (cos phi, sin phi) on quarter-circle [0, pi/2] where phi = arccos(sqrt(q))!
    # Check density of phi: q = cos^2 phi -> dq = -2 cos phi sin phi dphi = -sin(2 phi) dphi.
    # Quantizing q uniformly in [0,1] or phi in [0, pi/2]: let's quantize phi1, phi2, alpha in [0, pi/2] with exact Pi-multiples!
    alpha = torch.atan2(torch.sqrt(s23), torch.sqrt(s01))  # [0, pi/2]
    phi1 = torch.atan2(r[:, 1], r[:, 0])                   # [0, pi/2]
    phi2 = torch.atan2(r[:, 3], r[:, 2])                   # [0, pi/2]

    astep = (0.5 * math.pi) / K
    ka = torch.floor(alpha / astep).long().clamp(0, K - 1)
    kp1 = torch.floor(phi1 / astep).long().clamp(0, K - 1)
    kp2 = torch.floor(phi2 / astep).long().clamp(0, K - 1)

    alpha_q = (ka.float() + 0.5) * astep
    phi1_q = (kp1.float() + 0.5) * astep
    phi2_q = (kp2.float() + 0.5) * astep

    # 3. Quantize global 8D radius R with Chi_8 Lloyd-Max
    Rq = quant_1d_codebook(R, LM_CHI8[rad_bits]) * ang_shrink

    r0_q = Rq * torch.cos(alpha_q) * torch.cos(phi1_q)
    r1_q = Rq * torch.cos(alpha_q) * torch.sin(phi1_q)
    r2_q = Rq * torch.sin(alpha_q) * torch.cos(phi2_q)
    r3_q = Rq * torch.sin(alpha_q) * torch.sin(phi2_q)
    rq = torch.stack([r0_q, r1_q, r2_q, r3_q], dim=1)

    zq = torch.stack([rq * torch.cos(theta_q), rq * torch.sin(theta_q)], dim=2)
    return zq.reshape(orig_shape) * rms


def build_e8_shell1() -> torch.Tensor:
    """All 240 minimal vectors (norm^2 = 2, normalized to unit sphere S^7) of E_8."""
    vecs = []
    # 112 vectors: (+-1, +-1, 0^6)
    for i in range(8):
        for j in range(i + 1, 8):
            for s1 in (-1.0, 1.0):
                for s2 in (-1.0, 1.0):
                    v = [0.0] * 8
                    v[i] = s1
                    v[j] = s2
                    vecs.append(v)
    # 128 vectors: (+-1/2)^8 with even number of minus signs
    for mask in range(256):
        v = [0.5 if ((mask >> b) & 1) == 0 else -0.5 for b in range(8)]
        if sum(1 for x in v if x < 0) % 2 == 0:
            vecs.append(v)
    U = torch.tensor(vecs, dtype=torch.float32)
    U = U / torch.norm(U, dim=1, keepdim=True)
    assert U.shape == (240, 8)
    return U


E8_SHELL1 = build_e8_shell1()  # (240, 8) on S^7


def nearest_e8(x: torch.Tensor) -> torch.Tensor:
    """Exact Conway-Sloane O(1) nearest lattice point in E_8 = D_8 U (D_8 + 1/2)."""
    # Candidate 1: nearest in D_8 (integers with even sum)
    r1 = torch.round(x)
    s1 = r1.sum(dim=-1)
    odd1 = (torch.round(s1).long() & 1) != 0
    if odd1.any():
        d1 = x - r1
        worst1 = torch.argmax(torch.abs(d1), dim=-1)
        adj1 = torch.where(d1.gather(-1, worst1.unsqueeze(-1)).squeeze(-1) >= 0, 1.0, -1.0)
        r1 = r1.clone()
        r1[odd1, worst1[odd1]] += adj1[odd1]

    # Candidate 2: nearest in D_8 + 1/2
    x2 = x - 0.5
    r2 = torch.round(x2)
    s2 = r2.sum(dim=-1)
    odd2 = (torch.round(s2).long() & 1) != 0
    if odd2.any():
        d2 = x2 - r2
        worst2 = torch.argmax(torch.abs(d2), dim=-1)
        adj2 = torch.where(d2.gather(-1, worst2.unsqueeze(-1)).squeeze(-1) >= 0, 1.0, -1.0)
        r2 = r2.clone()
        r2[odd2, worst2[odd2]] += adj2[odd2]
    r2 = r2 + 0.5

    err1 = torch.sum((x - r1) ** 2, dim=-1)
    err2 = torch.sum((x - r2) ** 2, dim=-1)
    return torch.where((err1 <= err2).unsqueeze(-1), r1, r2)


def e8_ball_count_approx(R2_max: int) -> int:
    """Exact number of E_8 lattice points with ||v||^2 <= R2_max via 240 * sigma_3(m)."""
    total = 1  # origin
    for m in range(1, R2_max // 2 + 1):
        # sigma_3(m)
        s3 = sum(d ** 3 for d in range(1, m + 1) if m % d == 0)
        total += 240 * s3
    return total


def quant_e8_ball(w: torch.Tensor, target_bpw: float) -> tuple[torch.Tensor, float]:
    """
    Siliquant-style E_8 spherical ball quantization with ZERO per-block scale (global scale only!).
    At target_bpw R, codebook size <= 2^(8R).
    We choose the largest even R2_max with N_E8(R2_max) <= 2^(8R), optimize global scale s via grid search
    (strictly 1 global float!), project onto E_8 ball of norm^2 <= R2_max.
    """
    budget = 1 << int(round(8 * target_bpw))
    R2_max = 0
    best_count = 1
    for m in range(1, 200):
        cnt = e8_ball_count_approx(2 * m)
        if cnt <= budget:
            R2_max = 2 * m
            best_count = cnt
        else:
            break
    actual_bpw = math.log2(best_count) / 8.0

    orig_shape = w.shape
    flat = w.reshape(-1)
    rms = torch.sqrt(torch.mean(flat * flat)).clamp_min(1e-12)
    z = (flat / rms).reshape(-1, 8)
    # Sample subset for fast global scale s selection (1 scalar!)
    sub = z[: min(20000, z.shape[0])]
    # Nominal scale: map 8D RMS sqrt(8) into ~0.65 * sqrt(R2_max)
    s_nom = math.sqrt(R2_max / 8.0)
    best_s = s_nom
    best_mse = 1e30
    for mult in np.linspace(0.45, 1.35, 19):
        s = s_nom * float(mult)
        q = nearest_e8(sub * s)
        n2 = torch.sum(q * q, dim=-1)
        over = n2 > R2_max + 0.25
        if over.any():
            # Radial pullback inside ball (nearest point on boundary shell)
            x_over = sub[over] * s
            x_norm = torch.norm(x_over, dim=-1, keepdim=True).clamp_min(1e-12)
            # Scale down slightly inside ball radius and re-snap
            q_in = nearest_e8(x_over * (math.sqrt(R2_max) * 0.92 / x_norm))
            n2_in = torch.sum(q_in * q_in, dim=-1)
            # Fallback to shell 1 scaled if still outside
            still = n2_in > R2_max + 0.25
            if still.any():
                # Map to nearest shell-1 direction
                dots = x_over[still] @ E8_SHELL1.T
                best_u = E8_SHELL1[torch.argmax(dots, dim=-1)]
                q_in[still] = best_u * math.sqrt(2.0)
            q = q.clone()
            q[over] = q_in
        recon = q / s
        mse = torch.mean((sub - recon) ** 2).item()
        if mse < best_mse:
            best_mse = mse
            best_s = s

    # Apply best_s to full tensor
    q = nearest_e8(z * best_s)
    n2 = torch.sum(q * q, dim=-1)
    over = n2 > R2_max + 0.25
    if over.any():
        x_over = z[over] * best_s
        x_norm = torch.norm(x_over, dim=-1, keepdim=True).clamp_min(1e-12)
        q_in = nearest_e8(x_over * (math.sqrt(R2_max) * 0.92 / x_norm))
        n2_in = torch.sum(q_in * q_in, dim=-1)
        still = n2_in > R2_max + 0.25
        if still.any():
            dots = x_over[still] @ E8_SHELL1.T
            best_u = E8_SHELL1[torch.argmax(dots, dim=-1)]
            q_in[still] = best_u * math.sqrt(2.0)
        q = q.clone()
        q[over] = q_in
    recon = (q / best_s).reshape(orig_shape) * rms
    return recon, actual_bpw


def quant_s7_e8_shell_gain_shape(w: torch.Tensor, rad_bits: int, use_shell2: bool = False) -> tuple[torch.Tensor, float]:
    """
    Pure-Shell S^7 Gain-Shape Quantizer:
      - Direction u in S^7 quantized to nearest of 240 E_8 Shell-1 unit roots (7.907 bits)
        [or Shell-1+2 if use_shell2=True: 240 + 2160 = 2400 directions = 11.229 bits]
      - Exact radial projection g = <x, u*> quantized via Lloyd-Max (rad_bits)
      Exact bpw = (log2(N_dir) + rad_bits) / 8. ZERO per-block scale!
    """
    orig_shape = w.shape
    flat = w.reshape(-1)
    rms = torch.sqrt(torch.mean(flat * flat)).clamp_min(1e-12)
    z = (flat / rms).reshape(-1, 8)

    if not use_shell2:
        # Fast exact E8 Shell-1 argmax dot product in chunks!
        N = z.shape[0]
        g_list = []
        idx_list = []
        chunk = 65536
        for i in range(0, N, chunk):
            zc = z[i : i + chunk]
            dots = zc @ E8_SHELL1.T  # (chunk, 240)
            g_c, idx_c = torch.max(dots, dim=-1)
            g_list.append(g_c)
            idx_list.append(idx_c)
        g = torch.cat(g_list, dim=0)
        idx = torch.cat(idx_list, dim=0)
        # g = R * cos(angle), compute Lloyd-Max codebook for g on Gaussian (or empirical 1-scalar-scaled)
        # Better: use Chi_8 LM scaled by E[cos(angle)] on Gaussian = 0.8806 (exact analytic/MC constant!)
        # Actually, g_gauss_mean / chi8_mean is a fixed universal constant independent of weights!
        # Let's compute universal constant from _CHI8 / shell1 once or exact LM on g of Gaussian:
        cb = LM_CHI8[rad_bits] * 0.8756
        gq = quant_1d_codebook(g, cb)
        zq = E8_SHELL1[idx] * gq.unsqueeze(-1)
        bpw = (math.log2(240) + rad_bits) / 8.0
        return zq.reshape(orig_shape) * rms, bpw
    else:
        # Shell-1 (norm^2=2, 240) + Shell-2 (norm^2=4, 2160): normalize both onto S^7 -> 2400 unit directions
        # Fast exact projection via nearest_e8 on scaled unit vector? No, 2400x8 matrix multiply in chunks is <0.3s!
        raise NotImplementedError


def build_e8_shell12() -> torch.Tensor:
    """All 240 (norm^2=2) + 2160 (norm^2=4) = 2400 unit directions of E_8 on S^7."""
    vecs = []
    # Shell 1 (240):
    vecs.extend((E8_SHELL1 * math.sqrt(2.0)).tolist())
    # Shell 2 (norm^2 = 4):
    # Type A: (+-2, 0^7) -> 16
    for i in range(8):
        for s in (-2.0, 2.0):
            v = [0.0] * 8
            v[i] = s
            vecs.append(v)
    # Type B: (+-1)^4, 0^4 -> C(8,4)*16 = 70*16 = 1120
    from itertools import combinations
    for comb in combinations(range(8), 4):
        for mask in range(16):
            v = [0.0] * 8
            for idx_b, pos in enumerate(comb):
                v[pos] = 1.0 if ((mask >> idx_b) & 1) == 0 else -1.0
            vecs.append(v)
    # Type C: (+-3/2, (+-1/2)^7) with even number of minus signs? Wait: sum must be even!
    # Wait: 3/2 + 7*(1/2) = 5 (odd!). Flipping one 1/2 to -1/2 changes sum by -1; flipping 3/2 to -3/2 changes sum by -3 (odd!).
    # So total number of minus signs must be ODD -> 8 * 128 = 1024! Total: 16 + 1120 + 1024 = 2160!!
    for big_pos in range(8):
        for mask in range(256):
            v = []
            neg = 0
            for pos in range(8):
                sign = -1.0 if ((mask >> pos) & 1) else 1.0
                if sign < 0:
                    neg += 1
                v.append(sign * (1.5 if pos == big_pos else 0.5))
            if neg % 2 == 1:
                vecs.append(v)
    U = torch.tensor(vecs, dtype=torch.float32)
    U = U / torch.norm(U, dim=1, keepdim=True)
    assert U.shape == (2400, 8), f"Expected 2400, got {U.shape}"
    return U


E8_SHELL12 = build_e8_shell12()  # (2400, 8)


def quant_s7_e8_shell12_gain_shape(w: torch.Tensor, rad_bits: int) -> tuple[torch.Tensor, float]:
    orig_shape = w.shape
    flat = w.reshape(-1)
    rms = torch.sqrt(torch.mean(flat * flat)).clamp_min(1e-12)
    z = (flat / rms).reshape(-1, 8)
    N = z.shape[0]
    g_list, idx_list = [], []
    chunk = 8192
    for i in range(0, N, chunk):
        zc = z[i : i + chunk]
        dots = zc @ E8_SHELL12.T
        g_c, idx_c = torch.max(dots, dim=-1)
        g_list.append(g_c)
        idx_list.append(idx_c)
    g = torch.cat(g_list, dim=0)
    idx = torch.cat(idx_list, dim=0)
    # Universal Gaussian mean projection factor onto 2400-point E8 Shell1+2 on S^7 (~0.9225)
    # Compute exact universal factor on 10k Gaussian draws once? Let's precompute cleanly!
    cb = LM_CHI8[rad_bits] * _E8_S12_COS_MEAN
    gq = quant_1d_codebook(g, cb)
    zq = E8_SHELL12[idx] * gq.unsqueeze(-1)
    bpw = (math.log2(2400) + rad_bits) / 8.0
    return zq.reshape(orig_shape) * rms, bpw


# Precompute exact universal Gaussian projection factors (zero data leakage!)
with torch.no_grad():
    _zg = torch.tensor(RNG.standard_normal((16384, 8)), dtype=torch.float32)
    _rn = torch.norm(_zg, dim=-1).clamp_min(1e-12)
    _E8_S1_COS_MEAN = float((torch.max(_zg @ E8_SHELL1.T, dim=-1).values / _rn).mean().item())
    _E8_S12_COS_MEAN = float((torch.max(_zg @ E8_SHELL12.T, dim=-1).values / _rn).mean().item())


def quant_s7_e8_shell1_gain_shape(w: torch.Tensor, rad_bits: int) -> tuple[torch.Tensor, float]:
    orig_shape = w.shape
    flat = w.reshape(-1)
    rms = torch.sqrt(torch.mean(flat * flat)).clamp_min(1e-12)
    z = (flat / rms).reshape(-1, 8)
    N = z.shape[0]
    g_list, idx_list = [], []
    chunk = 32768
    for i in range(0, N, chunk):
        zc = z[i : i + chunk]
        dots = zc @ E8_SHELL1.T
        g_c, idx_c = torch.max(dots, dim=-1)
        g_list.append(g_c)
        idx_list.append(idx_c)
    g = torch.cat(g_list, dim=0)
    idx = torch.cat(idx_list, dim=0)
    cb = LM_CHI8[rad_bits] * _E8_S1_COS_MEAN
    gq = quant_1d_codebook(g, cb)
    zq = E8_SHELL1[idx] * gq.unsqueeze(-1)
    bpw = (math.log2(240) + rad_bits) / 8.0
    return zq.reshape(orig_shape) * rms, bpw


def ellipsoid_whiten_sinkhorn(W: torch.Tensor, n_iter: int = 8) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, float]:
    """
    Paradigm 2 ("Every geometry is a deformation of a sphere"):
    Factor W ~ diag(d_r) @ W_sphere @ diag(d_c) via alternating RMS normalization (Sinkhorn-L2)
    so every row and every column of W_sphere has unit RMS!
    Returns (W_sphere, d_r_fp16, d_c_fp16, extra_bpw) where extra_bpw counts EVERY FP16 bit of d_r, d_c!
    """
    m, n = W.shape
    d_r = torch.ones(m, dtype=torch.float32)
    d_c = torch.ones(n, dtype=torch.float32)
    X = W.clone()
    for _ in range(n_iter):
        r_rms = torch.sqrt(torch.mean(X * X, dim=1)).clamp_min(1e-8)
        X = X / r_rms.unsqueeze(1)
        d_r = d_r * r_rms
        c_rms = torch.sqrt(torch.mean(X * X, dim=0)).clamp_min(1e-8)
        X = X / c_rms.unsqueeze(0)
        d_c = d_c * c_rms
    # Quantize scales honestly to FP16 (16 bits per row + 16 bits per col!)
    d_r_q = d_r.half().float()
    d_c_q = d_c.half().float()
    W_sphere = W / (d_r_q.unsqueeze(1) * d_c_q.unsqueeze(0)).clamp_min(1e-12)
    extra_bpw = 16.0 * (m + n) / float(m * n)
    return W_sphere, d_r_q, d_c_q, extra_bpw


def apply_block_hadamard(W: torch.Tensor, block_size: int) -> torch.Tensor:
    """Orthogonal sphere symmetry H_{block_size} along last dim (0 bpw overhead!)."""
    m, n = W.shape
    H = hadamard(block_size)
    return (W.reshape(m, n // block_size, block_size) @ H).reshape(m, n)


def eval_layer(name: str, W: torch.Tensor):
    m, n = W.shape
    # Check anisotropy diagnostics (how deformed is W from an isotropic sphere?)
    r_rms = torch.sqrt(torch.mean(W * W, dim=1))
    c_rms = torch.sqrt(torch.mean(W * W, dim=0))
    kurt = float((torch.mean(W ** 4) / (torch.mean(W ** 2) ** 2)).item())
    row_ratio = float((r_rms.max() / r_rms.min().clamp_min(1e-12)).item())
    col_ratio = float((c_rms.max() / c_rms.min().clamp_min(1e-12)).item())
    print(f"\n{'='*86}")
    print(f"TENSOR: {name}  shape={m}x{n} ({m*n:,} weights)  kurtosis={kurt:.2f} (sphere=3.00)  "
          f"row_max/min={row_ratio:.2f}x  col_max/min={col_ratio:.2f}x")
    print(f"{'='*86}")
    print(f"{'Method':<48} | {'Exact bpw':>9} | {'SNR (dB)':>9} | {'vs CartLM':>9}")
    print("-" * 86)

    # Precompute deformed-sphere inverse (Paradigm 2): Ellipsoid Sinkhorn + H64 orthogonal sphere map
    W_ell, dr, dc, ell_bpw = ellipsoid_whiten_sinkhorn(W, n_iter=8)
    W_ell_H64 = apply_block_hadamard(W_ell, 64)
    W_raw_H64 = apply_block_hadamard(W, 64)
    kurt_ell_h64 = float((torch.mean(W_ell_H64 ** 4) / (torch.mean(W_ell_H64 ** 2) ** 2)).item())
    print(f"  [Sphere-Map Diagnostic] After Ellipsoid-Whiten+H64: kurtosis={kurt_ell_h64:.3f} "
          f"(overhead=+{ell_bpw:.4f} bpw FP16 row/col radii)")
    print("-" * 86)

    def unwhiten(Wq_sphere: torch.Tensor) -> torch.Tensor:
        return Wq_sphere * dr.unsqueeze(1) * dc.unsqueeze(0)

    def unwhiten_H64(Wq_rot: torch.Tensor) -> torch.Tensor:
        return apply_block_hadamard(Wq_rot, 64) * dr.unsqueeze(1) * dc.unsqueeze(0)

    # ---- REGIME 1: ~1.50 bpw (Ultra-Low-Bit Spherical Shell Regime!) ----
    q_s7_15, b_s7_15 = quant_s7_e8_shell1_gain_shape(W, rad_bits=4)
    q_s7_15_eh, _ = quant_s7_e8_shell1_gain_shape(W_ell_H64, rad_bits=4)
    q_e8_15, b_e8_15 = quant_e8_ball(W, 1.50)
    q_e8_15_eh, _ = quant_e8_ball(W_ell_H64, 1.50)
    q_pol_15 = quant_2d_polar_pi(W, ang_bits=2, rad_bits=1)
    q_pol_15_eh = quant_2d_polar_pi(W_ell_H64, ang_bits=2, rad_bits=1)
    print(f"{'[1.5b] 2D Polar Pi-Phase (2b ang+1b rad) RAW':<48} | {1.5000:>9.4f} | {snr_db(W, q_pol_15):>9.3f} | {'--':>9}")
    print(f"{'[1.5b] 2D Polar Pi-Phase + SphereMap(Ell+H64)':<48} | {1.5000+ell_bpw:>9.4f} | {snr_db(W, unwhiten_H64(q_pol_15_eh)):>9.3f} | {'--':>9}")
    print(f"{'[1.5b] E8 Multi-Shell Ball RAW':<48} | {b_e8_15:>9.4f} | {snr_db(W, q_e8_15):>9.3f} | {'--':>9}")
    print(f"{'[1.5b] E8 Multi-Shell Ball + SphereMap(Ell+H64)':<48} | {b_e8_15+ell_bpw:>9.4f} | {snr_db(W, unwhiten_H64(q_e8_15_eh)):>9.3f} | {'--':>9}")
    print(f"{'[1.5b] Pure-Shell S^7(E8-240)+4b Rad RAW':<48} | {b_s7_15:>9.4f} | {snr_db(W, q_s7_15):>9.3f} | {'--':>9}")
    print(f"{'[1.5b] Pure-Shell S^7(E8-240)+4b + SphereMap':<48} | {b_s7_15+ell_bpw:>9.4f} | {snr_db(W, unwhiten_H64(q_s7_15_eh)):>9.3f} | {'--':>9}")
    print("-" * 86)

    # ---- REGIME 2: 2.00 bpw ----
    base2 = snr_db(W, quant_cartesian_lloyd_max(W, 2))
    rows_2 = [
        ("[2.0b] Cartesian Uniform RAW", 2.0, quant_cartesian_uniform(W, 2)),
        ("[2.0b] Cartesian Lloyd-Max RAW", 2.0, quant_cartesian_lloyd_max(W, 2)),
        ("[2.0b] Cartesian Lloyd-Max + H64 ONLY", 2.0, apply_block_hadamard(quant_cartesian_lloyd_max(W_raw_H64, 2), 64)),
        ("[2.0b] Cartesian Lloyd-Max + Ellipsoid ONLY", 2.0 + ell_bpw, unwhiten(quant_cartesian_lloyd_max(W_ell, 2))),
        ("[2.0b] Cartesian Lloyd-Max + SphereMap(Ell+H64)", 2.0 + ell_bpw, unwhiten_H64(quant_cartesian_lloyd_max(W_ell_H64, 2))),
        ("[2.0b] 2D Polar Pi-Phase (3b ang+1b rad) RAW", 2.0, quant_2d_polar_pi(W, 3, 1)),
        ("[2.0b] 2D Polar Pi-Phase + SphereMap(Ell+H64)", 2.0 + ell_bpw, unwhiten_H64(quant_2d_polar_pi(W_ell_H64, 3, 1))),
        ("[2.0b] 8D Clifford-Torus Pi (2b*4+2b*3+2b) RAW", 2.0, quant_clifford_torus_8d(W, 2, 2, 2)),
        ("[2.0b] 8D Clifford-Torus Pi + SphereMap(Ell+H64)", 2.0 + ell_bpw, unwhiten_H64(quant_clifford_torus_8d(W_ell_H64, 2, 2, 2))),
    ]
    q_e8_2, b_e8_2 = quant_e8_ball(W, 2.0)
    q_e8_2_h, _ = quant_e8_ball(W_raw_H64, 2.0)
    q_e8_2_eh, _ = quant_e8_ball(W_ell_H64, 2.0)
    q_s7_2_s12, b_s7_2_s12 = quant_s7_e8_shell12_gain_shape(W, rad_bits=5)
    q_s7_2_s12_eh, _ = quant_s7_e8_shell12_gain_shape(W_ell_H64, rad_bits=5)
    rows_2.extend([
        ("[2.0b] E8 Multi-Shell Ball RAW", b_e8_2, q_e8_2),
        ("[2.0b] E8 Multi-Shell Ball + H64 ONLY", b_e8_2, apply_block_hadamard(q_e8_2_h, 64)),
        ("[2.0b] E8 Multi-Shell Ball + SphereMap(Ell+H64)", b_e8_2 + ell_bpw, unwhiten_H64(q_e8_2_eh)),
        ("[2.0b] Pure-Shell S^7(E8-2400)+5b Rad RAW", b_s7_2_s12, q_s7_2_s12),
        ("[2.0b] Pure-Shell S^7(E8-2400)+5b + SphereMap", b_s7_2_s12 + ell_bpw, unwhiten_H64(q_s7_2_s12_eh)),
    ])
    for label, bpw, recon in rows_2:
        s = snr_db(W, recon)
        print(f"{label:<48} | {bpw:>9.4f} | {s:>9.3f} | {s - base2:>+9.3f}")
    print("-" * 86)

    # ---- REGIME 3: 3.00 bpw ----
    base3 = snr_db(W, quant_cartesian_lloyd_max(W, 3))
    q_e8_3, b_e8_3 = quant_e8_ball(W, 3.0)
    q_e8_3_eh, _ = quant_e8_ball(W_ell_H64, 3.0)
    rows_3 = [
        ("[3.0b] Cartesian Uniform RAW", 3.0, quant_cartesian_uniform(W, 3)),
        ("[3.0b] Cartesian Lloyd-Max RAW", 3.0, quant_cartesian_lloyd_max(W, 3)),
        ("[3.0b] Cartesian Lloyd-Max + SphereMap(Ell+H64)", 3.0 + ell_bpw, unwhiten_H64(quant_cartesian_lloyd_max(W_ell_H64, 3))),
        ("[3.0b] 2D Polar Pi-Phase (4b ang+2b rad) RAW", 3.0, quant_2d_polar_pi(W, 4, 2)),
        ("[3.0b] 2D Polar Pi-Phase + SphereMap(Ell+H64)", 3.0 + ell_bpw, unwhiten_H64(quant_2d_polar_pi(W_ell_H64, 4, 2))),
        ("[3.0b] 8D Clifford-Torus Pi (3b*4+3b*3+3b) RAW", 3.0, quant_clifford_torus_8d(W, 3, 3, 3)),
        ("[3.0b] 8D Clifford-Torus Pi + SphereMap(Ell+H64)", 3.0 + ell_bpw, unwhiten_H64(quant_clifford_torus_8d(W_ell_H64, 3, 3, 3))),
        ("[3.0b] E8 Multi-Shell Ball RAW", b_e8_3, q_e8_3),
        ("[3.0b] E8 Multi-Shell Ball + SphereMap(Ell+H64)", b_e8_3 + ell_bpw, unwhiten_H64(q_e8_3_eh)),
    ]
    for label, bpw, recon in rows_3:
        s = snr_db(W, recon)
        print(f"{label:<48} | {bpw:>9.4f} | {s:>9.3f} | {s - base3:>+9.3f}")


def main():
    t0 = time.time()
    torch.manual_seed(20261125)
    print(f"Universal Gaussian S^7 projection factors: E8_Shell1={_E8_S1_COS_MEAN:.5f}, E8_Shell1+2={_E8_S12_COS_MEAN:.5f}")
    # 1. Isotropic Gaussian Sphere Control (exact 1024x1024)
    W_gauss = torch.randn(1024, 1024, dtype=torch.float32)
    eval_layer("CONTROL: Isotropic Gaussian N(0,1)", W_gauss)

    # 2. Live Qwen/Qwen2.5-0.5B real weight tensors
    targets = [
        "model.layers.0.mlp.down_proj.weight",
        "model.layers.12.mlp.gate_proj.weight",
        "model.layers.12.mlp.down_proj.weight",
        "model.layers.12.self_attn.q_proj.weight",
        "model.layers.23.self_attn.o_proj.weight",
    ]
    with safe_open(MODEL_PATH, framework="pt", device="cpu") as f:
        for k in targets:
            W = f.get_tensor(k).float()
            eval_layer(k, W)
    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
