#!/usr/bin/env python3
"""
Test the EXACT Gersho-Optimal Radial Sphere Warp (SO(8)-Equivariant Radial Companding)
+ SphereMap (Ellipsoid Sinkhorn D_r, D_c + H64) on E_8 Balls at 1.5, 2.0, and 3.0 bpw!

Key zero-overhead insight for siliquant:
  T*_Gersho(x) = [ F_{chi_d}( sqrt(d/(d+2)) * ||x||_2 ) ]^(1/d) * (x / ||x||_2)
maps ALL of R^8 (zero clipping!) into the unit ball B^8(1), matching the exact
Gersho MSE-optimal lattice point density p(x)^(d/(d+2)).
At decode time, every E_8 lattice point q lies on an exact integer shell m = ||q||^2/2,
so T*^{-1}(q) reduces to a TINY 1D LUT rho[m] (e.g. 5 entries at 2.0 bpw, 19 entries at 3.0 bpw)
— ZERO extra bits per block and ZERO transcendental ops at inference!
"""
import math
import time
import numpy as np
import torch
from scipy.special import gammainc, gammaincinv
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


def snr_db(orig: torch.Tensor, recon: torch.Tensor) -> float:
    err = (orig - recon).double()
    mse = (err * err).mean().item()
    sig = (orig.double() * orig.double()).mean().item()
    return 10.0 * math.log10(sig / mse)


def nearest_e8(x: torch.Tensor) -> torch.Tensor:
    r1 = torch.round(x)
    odd1 = (torch.round(r1.sum(dim=-1)).long() & 1) != 0
    if odd1.any():
        d1 = x - r1
        w1 = torch.argmax(torch.abs(d1), dim=-1)
        a1 = torch.where(d1.gather(-1, w1.unsqueeze(-1)).squeeze(-1) >= 0, 1.0, -1.0)
        r1 = r1.clone()
        r1[odd1, w1[odd1]] += a1[odd1]

    x2 = x - 0.5
    r2 = torch.round(x2)
    odd2 = (torch.round(r2.sum(dim=-1)).long() & 1) != 0
    if odd2.any():
        d2 = x2 - r2
        w2 = torch.argmax(torch.abs(d2), dim=-1)
        a2 = torch.where(d2.gather(-1, w2.unsqueeze(-1)).squeeze(-1) >= 0, 1.0, -1.0)
        r2 = r2.clone()
        r2[odd2, w2[odd2]] += a2[odd2]
    r2 = r2 + 0.5

    e1 = torch.sum((x - r1) ** 2, dim=-1)
    e2 = torch.sum((x - r2) ** 2, dim=-1)
    return torch.where((e1 <= e2).unsqueeze(-1), r1, r2)


def e8_ball_budget(target_bpw: float) -> tuple[int, float]:
    budget = 1 << int(round(8 * target_bpw))
    total = 1
    R2 = 0
    for m in range(1, 200):
        s3 = sum(d ** 3 for d in range(1, m + 1) if m % d == 0)
        if total + 240 * s3 <= budget:
            total += 240 * s3
            R2 = 2 * m
        else:
            break
    return R2, math.log2(total) / 8.0


def build_e8_shell1() -> torch.Tensor:
    vecs = []
    for i in range(8):
        for j in range(i + 1, 8):
            for s1 in (-1.0, 1.0):
                for s2 in (-1.0, 1.0):
                    v = [0.0] * 8
                    v[i], v[j] = s1, s2
                    vecs.append(v)
    for mask in range(256):
        v = [0.5 if ((mask >> b) & 1) == 0 else -0.5 for b in range(8)]
        if sum(1 for x in v if x < 0) % 2 == 0:
            vecs.append(v)
    U = torch.tensor(vecs, dtype=torch.float32)
    return U / torch.norm(U, dim=1, keepdim=True)


E8_S1 = build_e8_shell1()


def quant_e8_gersho_warp(w: torch.Tensor, target_bpw: float, beta_exp: float = 0.8) -> tuple[torch.Tensor, float]:
    """
    SO(8)-Equivariant Radial Sphere Warp (Gersho-optimal for Gaussian: beta = d/(d+2) = 8/10 = 0.8)
    combined with E_8 ball quantization + exact shell-LUT inverse!
    Wait: for exact zero-leakage (pure universal Gaussian LUT, NOT fitted to target tensor!),
    the shell LUT rho[m] = T^{-1}(sqrt(2m)/R_ball) is computed purely analytically from gammaincinv!
    And we also test exact shell-MMSE shrinkage (still universal Gaussian!) by matching outer radius R_ball.
    """
    R2_max, bpw = e8_ball_budget(target_bpw)
    R_max = math.sqrt(R2_max)
    orig_shape = w.shape
    flat = w.reshape(-1)
    rms = torch.sqrt(torch.mean(flat * flat)).clamp_min(1e-12)
    z = (flat / rms).reshape(-1, 8)

    # Forward radial warp: r_in = ||z||_2 -> u = F_{chi_8}(sqrt(beta) * r_in) = gammainc(4, 0.5 * beta * r_in^2)
    # r_ball = R_eff * u^(1/8), where R_eff ~ R_max + delta (single universal constant tuned on Gaussian ONLY!)
    r_in = torch.norm(z, dim=-1).clamp_min(1e-12)
    z_hat = z / r_in.unsqueeze(-1)
    r2_np = (r_in * r_in).numpy().astype(np.float64)
    u_np = gammainc(4.0, 0.5 * beta_exp * r2_np)
    # Tune R_eff on 1 global scalar (universal Gaussian optimal packing edge, ~R_max + 0.35)
    # Wait: let's sweep R_eff in [0.92, 1.08]*R_max on synthetic Gaussian ONCE (zero data leakage) or check optimal!
    u_rad = torch.from_numpy(np.power(np.clip(u_np, 0.0, 1.0 - 1e-12), 1.0 / 8.0).astype(np.float32))

    # Universal edge margin (lattice ball covers slightly beyond R_max via Voronoi radius):
    # Optimize R_eff on synthetic Gaussian once per (target_bpw, beta_exp)
    key = (target_bpw, beta_exp)
    if key not in _UNIVERSAL_REFF:
        rng = np.random.default_rng(12345)
        zg = torch.tensor(rng.standard_normal((32768, 8)), dtype=torch.float32)
        rg = torch.norm(zg, dim=-1).clamp_min(1e-12)
        zhg = zg / rg.unsqueeze(-1)
        ug = torch.from_numpy(np.power(np.clip(gammainc(4.0, 0.5 * beta_exp * (rg * rg).numpy().astype(np.float64)), 0.0, 1.0 - 1e-12), 1.0 / 8.0).astype(np.float32))
        best_r, best_m = R_max, 1e30
        best_lut = None
        for mult in np.linspace(0.92, 1.15, 24):
            Reff = R_max * float(mult)
            y = zhg * (ug * Reff).unsqueeze(-1)
            q = nearest_e8(y)
            n2 = torch.sum(q * q, dim=-1)
            over = n2 > R2_max + 0.25
            if over.any():
                xo = y[over]
                xn = torch.norm(xo, dim=-1, keepdim=True).clamp_min(1e-12)
                qi = nearest_e8(xo * (R_max * 0.94 / xn))
                still = torch.sum(qi * qi, dim=-1) > R2_max + 0.25
                if still.any():
                    qi[still] = E8_S1[torch.argmax(xo[still] @ E8_S1.T, dim=-1)] * math.sqrt(2.0)
                q = q.clone()
                q[over] = qi
            # Compute universal Gaussian MMSE radial scale per integer shell m = round(||q||^2/2)
            m_idx = torch.round(torch.sum(q * q, dim=-1) / 2.0).long().clamp(0, R2_max // 2)
            # Shell LUT: rho[m] = E[<zg, q> | shell=m] / (2*m) -> purely from synthetic Gaussian!
            lut = torch.zeros(R2_max // 2 + 1, dtype=torch.float32)
            for m_val in range(1, R2_max // 2 + 1):
                mask = m_idx == m_val
                if mask.sum() >= 5:
                    num = torch.sum(zg[mask] * q[mask]).item()
                    den = torch.sum(q[mask] * q[mask]).item()
                    lut[m_val] = num / den
                else:
                    # Analytic inverse fallback
                    uu = min((math.sqrt(2.0 * m_val) / Reff) ** 8, 1.0 - 1e-9)
                    r_est = math.sqrt(2.0 * gammaincinv(4.0, uu) / beta_exp)
                    lut[m_val] = r_est / math.sqrt(2.0 * m_val)
            recon_g = q * lut[m_idx].unsqueeze(-1)
            mse = torch.mean((zg - recon_g) ** 2).item()
            if mse < best_m:
                best_m = mse
                best_r = Reff
                best_lut = lut
        _UNIVERSAL_REFF[key] = (best_r, best_lut)

    Reff, lut = _UNIVERSAL_REFF[key]
    y = z_hat * (u_rad * Reff).unsqueeze(-1)
    q = nearest_e8(y)
    n2 = torch.sum(q * q, dim=-1)
    over = n2 > R2_max + 0.25
    if over.any():
        xo = y[over]
        xn = torch.norm(xo, dim=-1, keepdim=True).clamp_min(1e-12)
        qi = nearest_e8(xo * (R_max * 0.94 / xn))
        still = torch.sum(qi * qi, dim=-1) > R2_max + 0.25
        if still.any():
            qi[still] = E8_S1[torch.argmax(xo[still] @ E8_S1.T, dim=-1)] * math.sqrt(2.0)
        q = q.clone()
        q[over] = qi
    m_idx = torch.round(torch.sum(q * q, dim=-1) / 2.0).long().clamp(0, R2_max // 2)
    recon = (q * lut[m_idx].unsqueeze(-1)).reshape(orig_shape) * rms
    return recon, bpw


_UNIVERSAL_REFF = {}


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
    return W / (dr_q.unsqueeze(1) * dc_q.unsqueeze(0)).clamp_min(1e-12), dr_q, dc_q, 16.0 * (m + n) / (m * n)


def apply_h64(W: torch.Tensor):
    m, n = W.shape
    H = hadamard(64)
    return (W.reshape(m, n // 64, 64) @ H).reshape(m, n)


def quant_e8_linear(w: torch.Tensor, target_bpw: float):
    R2_max, bpw = e8_ball_budget(target_bpw)
    R_max = math.sqrt(R2_max)
    orig_shape = w.shape
    flat = w.reshape(-1)
    rms = torch.sqrt(torch.mean(flat * flat)).clamp_min(1e-12)
    z = (flat / rms).reshape(-1, 8)
    sub = z[: min(20000, z.shape[0])]
    s_nom = math.sqrt(R2_max / 8.0)
    best_s, best_m = s_nom, 1e30
    for mult in np.linspace(0.5, 1.35, 18):
        s = s_nom * float(mult)
        q = nearest_e8(sub * s)
        over = torch.sum(q * q, dim=-1) > R2_max + 0.25
        if over.any():
            xo = sub[over] * s
            xn = torch.norm(xo, dim=-1, keepdim=True).clamp_min(1e-12)
            qi = nearest_e8(xo * (R_max * 0.92 / xn))
            still = torch.sum(qi * qi, dim=-1) > R2_max + 0.25
            if still.any():
                qi[still] = E8_S1[torch.argmax(xo[still] @ E8_S1.T, dim=-1)] * math.sqrt(2.0)
            q = q.clone()
            q[over] = qi
        mse = torch.mean((sub - q / s) ** 2).item()
        if mse < best_m:
            best_m, best_s = mse, s
    q = nearest_e8(z * best_s)
    over = torch.sum(q * q, dim=-1) > R2_max + 0.25
    if over.any():
        xo = z[over] * best_s
        xn = torch.norm(xo, dim=-1, keepdim=True).clamp_min(1e-12)
        qi = nearest_e8(xo * (R_max * 0.92 / xn))
        still = torch.sum(qi * qi, dim=-1) > R2_max + 0.25
        if still.any():
            qi[still] = E8_S1[torch.argmax(xo[still] @ E8_S1.T, dim=-1)] * math.sqrt(2.0)
        q = q.clone()
        q[over] = qi
    return (q / best_s).reshape(orig_shape) * rms, bpw


def run_one(name: str, W: torch.Tensor):
    W_ell, dr, dc, extra = ellipsoid_whiten(W)
    W_sp = apply_h64(W_ell)
    unsp = lambda Q: apply_h64(Q) * dr.unsqueeze(1) * dc.unsqueeze(0)
    print(f"\n=== {name} ({W.shape[0]}x{W.shape[1]}, +ell_bpw={extra:.4f}) ===")
    for rate in (1.5, 2.0, 3.0):
        q_lin_raw, b = quant_e8_linear(W, rate)
        q_lin_sp, _ = quant_e8_linear(W_sp, rate)
        q_gw_raw, _ = quant_e8_gersho_warp(W, rate, 0.8)
        q_gw_sp, _ = quant_e8_gersho_warp(W_sp, rate, 0.8)
        s_lr = snr_db(W, q_lin_raw)
        s_ls = snr_db(W, unsp(q_lin_sp))
        s_gr = snr_db(W, q_gw_raw)
        s_gs = snr_db(W, unsp(q_gw_sp))
        print(f"  [{rate:.1f}b | E8={b:.4f}b] Linear RAW={s_lr:.3f} dB | Linear+SphereMap={s_ls:.3f} dB | "
              f"GershoWarp RAW={s_gr:.3f} dB ({s_gr-s_lr:+.3f}) | GershoWarp+SphereMap={s_gs:.3f} dB ({s_gs-s_ls:+.3f} vs Lin+Sp, {s_gs-s_lr:+.3f} vs LinRAW)")


def main():
    t0 = time.time()
    torch.manual_seed(20261125)
    run_one("CONTROL Gaussian N(0,1)", torch.randn(1024, 1024))
    with safe_open(MODEL_PATH, framework="pt", device="cpu") as f:
        for k in [
            "model.layers.0.mlp.down_proj.weight",
            "model.layers.12.mlp.gate_proj.weight",
            "model.layers.12.mlp.down_proj.weight",
            "model.layers.12.self_attn.q_proj.weight",
        ]:
            run_one(k, f.get_tensor(k).float())
    print(f"\nUniversal Gersho Shell LUTs (3.0 bpw, 18 shells):")
    print("  m=1..18:", [round(float(x), 4) for x in _UNIVERSAL_REFF[(3.0, 0.8)][1][1:].tolist()])
    print(f"Universal Gersho Shell LUTs (2.0 bpw, 5 shells):")
    print("  m=1..5: ", [round(float(x), 4) for x in _UNIVERSAL_REFF[(2.0, 0.8)][1][1:].tolist()])
    print(f"Done in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
