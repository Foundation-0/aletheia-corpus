#!/usr/bin/env python3
"""CPU-only SOP-27 verification: WD-CSD (Kubo-Ando) x Bilinear Quantization Unity & Obstructions.

Verifies (strictly CPU-only, 0 bare asserts, deterministic 3x R4):
  1. Exact fractions.Fraction 2x2 operator theorems:
     - Bures-Fidelity CS slack min: tr(M A) tr(M^-1 B) >= ||A^{1/2} B^{1/2}||_1^2, iff M = c (A^-1 # B).
     - SmoothQuant diagonal 1x1 restriction & exact cancellation under per-row/g128 W4:
       J_quant(diag(s)) == J_quant(I) identically.
     - Schur-Horn + Kubo-Ando bilinear variance lower bound:
       J_quant(L) >= ||A^{1/2} B^{1/2}||_1^2 / D, achieved iff M = c(A^-1 # B) & U = V_G H_D.
     - Obstruction 1 (Sigma_{K|C} vs Sigma_K = Sigma_{K|C} + Sigma_C): exact rational counterexample
       where L_{K|C}*H_2 blows up J_quant 3.25x (2.39x worse than I) and L_K*H_2 blows up CS_intra 3.25x.
  2. FP64 D=128 exact spectral check against ||A^{1/2} B^{1/2}||_1^2 and / D.
  3. Real Dory2.0-4B-BF16 audit:
     - All 29 attention layers (696 true GQA Q-KV pairs): pure-weight cond(L) in [1.57, 4.06].
     - L5 matched GQA clustered regime (Obstruction 1 live check) + misaligned-subspace regime
       comparing RTN_W4 vs Stoch_W4 (Obstruction 3: rank-coherent RTN off-diagonal bias).

Run strictly on CPU with:
  CUDA_VISIBLE_DEVICES="" python3 -I -B verify_sop27_quant_unity.py
"""
from __future__ import annotations

from fractions import Fraction
import glob
import json
import math
import os
from pathlib import Path
import sys

os.environ["CUDA_VISIBLE_DEVICES"] = ""

import torch
from safetensors import safe_open

AUDIT_DIR = Path(__file__).resolve().parent
SPRINT_DIR = AUDIT_DIR.parent
ENGINE_DIR = SPRINT_DIR / "frontier_multiplier/wd_csd_engine"
sys.path.insert(0, str(ENGINE_DIR))

from wd_csd_calibrator import compute_kubo_ando_congruence  # noqa: E402


def require(cond: bool, msg: str) -> None:
    """R4-safe check active even under python -O."""
    if not cond:
        raise RuntimeError(msg)


def f_mm(x: list[list[Fraction]], y: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(x)
    return [[sum(x[i][k] * y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def f_tr(x: list[list[Fraction]]) -> Fraction:
    return sum((x[i][i] for i in range(len(x))), Fraction(0))


def f_T(x: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[x[j][i] for j in range(len(x))] for i in range(len(x))]


def f_inv2(x: list[list[Fraction]]) -> list[list[Fraction]]:
    det = x[0][0] * x[1][1] - x[0][1] * x[1][0]
    require(det != 0, "Singular 2x2 matrix")
    return [[x[1][1] / det, -x[0][1] / det], [-x[1][0] / det, x[0][0] / det]]


def f_j_cs(L: list[list[Fraction]], A: list[list[Fraction]], B: list[list[Fraction]]) -> Fraction:
    M = f_mm(L, f_T(L))
    return f_tr(f_mm(M, A)) * f_tr(f_mm(f_inv2(M), B))


def f_j_quant(L: list[list[Fraction]], A: list[list[Fraction]], B: list[list[Fraction]]) -> Fraction:
    Ap = f_mm(f_T(L), f_mm(A, L))
    Li = f_inv2(L)
    Bp = f_mm(Li, f_mm(B, f_T(Li)))
    return sum((Ap[i][i] * Bp[i][i] for i in range(len(A))), Fraction(0))


def walsh_hadamard(n: int, dtype: torch.dtype = torch.float64) -> torch.Tensor:
    h = torch.ones((1, 1), dtype=dtype)
    while h.shape[0] < n:
        h = torch.cat([torch.cat([h, h], dim=1), torch.cat([h, -h], dim=1)], dim=0)
    require(h.shape[0] == n, f"Expected power of 2, got {n}")
    return h / math.sqrt(n)


def quant_group(w: torch.Tensor, bits: int = 4, group_size: int = 128, stoch: bool = False) -> torch.Tensor:
    qmax = 2 ** (bits - 1) - 1
    orig = w.shape
    if group_size == 0:
        s = w.abs().amax(dim=-1, keepdim=True) / qmax
        x = w / s.clamp_min(1e-30)
        q = (torch.floor(x) + (torch.rand_like(x) < (x - torch.floor(x))).to(w.dtype)) if stoch else x.round()
        return q.clamp(-qmax, qmax) * s
    wg = w.view(*orig[:-1], orig[-1] // group_size, group_size)
    s = wg.abs().amax(dim=-1, keepdim=True) / qmax
    x = wg / s.clamp_min(1e-30)
    q = (torch.floor(x) + (torch.rand_like(x) < (x - torch.floor(x))).to(w.dtype)) if stoch else x.round()
    return (q.clamp(-qmax, qmax) * s).view(orig)


def verify_exact_rationals() -> None:
    print("=== 1. Exact fractions.Fraction 2x2 Operator Theorems ===")
    QG = [[Fraction(3, 5), Fraction(4, 5)], [Fraction(-4, 5), Fraction(3, 5)]]
    G = f_mm(QG, f_mm([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(25)]], f_T(QG)))
    L_base = [[Fraction(4), Fraction(0)], [Fraction(0), Fraction(1)]]
    R = [[Fraction(4, 5), Fraction(-3, 5)], [Fraction(3, 5), Fraction(4, 5)]]
    A0 = f_mm(f_inv2(L_base), f_mm(G, f_inv2(L_base)))
    B0 = f_mm(L_base, f_mm(G, L_base))
    A = f_mm(f_T(R), f_mm(A0, R))
    B = f_mm(f_T(R), f_mm(B0, R))
    M_star = f_mm(f_T(R), f_mm(f_mm(L_base, f_T(L_base)), R))
    L_wd = f_mm(f_T(R), f_mm(L_base, R))
    H2 = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(-1)]]
    I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    L_diag = [[Fraction(7, 3), Fraction(0)], [Fraction(0), Fraction(5, 11)]]
    L_vh = f_mm(f_T(R), f_mm(L_base, f_mm(QG, H2)))

    require(f_mm(A, B) != f_mm(B, A), "Expected non-commuting A, B")
    require(f_mm(M_star, f_mm(A, M_star)) == B, "Riccati identity M* A M* == B failed")
    require(f_mm(L_wd, f_T(L_wd)) == M_star, "Symmetric sqrt check failed")

    cs_id, jq_id = f_j_cs(I2, A, B), f_j_quant(I2, A, B)
    cs_dg, jq_dg = f_j_cs(L_diag, A, B), f_j_quant(L_diag, A, B)
    cs_wd, jq_wd = f_j_cs(L_wd, A, B), f_j_quant(L_wd, A, B)
    cs_vh, jq_vh = f_j_cs(L_vh, A, B), f_j_quant(L_vh, A, B)

    require(cs_id == Fraction(1157521, 400), f"Unexpected cs_id={cs_id}")
    require(jq_id == Fraction(662024852, 390625), f"Unexpected jq_id={jq_id}")
    require(jq_dg == jq_id, f"Diagonal scaling must freeze J_quant: {jq_dg} != {jq_id}")
    require(cs_wd == Fraction(676) and cs_vh == Fraction(676), "Exact Bures-Fidelity min is 676")
    require(jq_wd == Fraction(626), f"Unexpected jq_wd={jq_wd}")
    require(jq_vh == Fraction(338), f"Exact Schur-Horn min is 338, got {jq_vh}")

    print(f"  [1A Non-commuting] Identity: CS={float(cs_id):.4f} ({cs_id}), J_q={float(jq_id):.4f} ({jq_id})")
    print(f"  [1A Non-commuting] Any_Diag: CS={float(cs_dg):.4f}, J_q={float(jq_dg):.4f} (IDENTICAL to I)")
    print(f"  [1A Non-commuting] WD_CSD  : CS={int(cs_wd)} (4.28x drop), J_q={int(jq_wd)} (2.71x drop)")
    print(f"  [1A Non-commuting] WD+VG*H2: CS={int(cs_vh)} (O(2)-inv), J_q={int(jq_vh)} (5.01x drop, exact LB)")

    # Obstruction 1: Sigma_{K|C} vs Sigma_K = Sigma_{K|C} + Sigma_C
    B_intra = [[Fraction(1, 16), Fraction(0)], [Fraction(0), Fraction(1)]]
    B_full = [[Fraction(16), Fraction(0)], [Fraction(0), Fraction(1)]]
    L_intra = [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1)]]
    L_full = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(1)]]
    L_intra_H = f_mm(L_intra, H2)
    L_full_H = f_mm(L_full, H2)

    cs_in, jq_in = f_j_cs(L_intra, I2, B_intra), f_j_quant(L_intra, I2, B_full)
    cs_in_h, jq_in_h = f_j_cs(L_intra_H, I2, B_intra), f_j_quant(L_intra_H, I2, B_full)
    cs_fu_h, jq_fu_h = f_j_cs(L_full_H, I2, B_intra), f_j_quant(L_full_H, I2, B_full)
    require(cs_in == Fraction(25, 16) and cs_in_h == Fraction(25, 16), "Expected CS_intra=25/16")
    require(jq_in == Fraction(17) and jq_in_h == Fraction(325, 8), f"Expected J_q(L_intra*H2)=325/8, got {jq_in_h}")
    require(cs_fu_h == Fraction(325, 64) and jq_fu_h == Fraction(25, 2), "Expected L_full*H2 (325/64, 25/2)")
    print(f"  [1B Gap 1 Counterexample] L_intra   : CS_intra={float(cs_in):.4f} ({cs_in}), J_q={float(jq_in):.4f}")
    print(f"  [1B Gap 1 Counterexample] L_intra*H2: CS_intra={float(cs_in_h):.4f} ({cs_in_h}), J_q={float(jq_in_h):.4f} ({jq_in_h}, 3.25x min!)")
    print(f"  [1B Gap 1 Counterexample] L_full*H2 : CS_intra={float(cs_fu_h):.4f} ({cs_fu_h}, 3.25x min!), J_q={float(jq_fu_h):.4f} ({jq_fu_h})")


def verify_fp64_d128() -> None:
    print("=== 2. FP64 D=128 Operator Bound Verification ===")
    torch.manual_seed(2026)
    D = 128
    # Build anisotropic misaligned A, B in FP64
    u1, _ = torch.linalg.qr(torch.randn(D, D, dtype=torch.float64))
    u2, _ = torch.linalg.qr(torch.randn(D, D, dtype=torch.float64))
    ev1 = torch.logspace(1.0, -1.5, D, dtype=torch.float64)
    ev2 = torch.logspace(-1.5, 1.0, D, dtype=torch.float64)
    A = u1 @ torch.diag(ev1) @ u1.T
    B = u2 @ torch.diag(ev2) @ u2.T
    A = 0.5 * (A + A.T)
    B = 0.5 * (B + B.T)

    cong = compute_kubo_ando_congruence(A.unsqueeze(0), B.unsqueeze(0), max_cond=1e6, eps_q=1e-12, eps_k=1e-12, invariance_tol=1e-9)
    Lq = cong.L_q[0]
    Lki = cong.L_k_inv[0]

    # Exact nuclear norm ||A^{1/2} B^{1/2}||_1
    wA, qA = torch.linalg.eigh(A)
    Ah = qA @ torch.diag(wA.clamp_min(0).sqrt()) @ qA.T
    P = 0.5 * (Ah @ B @ Ah + (Ah @ B @ Ah).T)
    nuc = float(torch.linalg.eigvalsh(P).clamp_min(0).sqrt().sum().item())
    cs_lb = nuc ** 2
    jq_lb = (nuc ** 2) / D

    H_had = walsh_hadamard(D, torch.float64)
    Gq = Lq.T @ A @ Lq
    _, vG = torch.linalg.eigh(Gq)
    U = vG @ H_had
    Lq_u = Lq @ U
    Lki_u = U.T @ Lki

    def eval_pair(L1: torch.Tensor, L2: torch.Tensor) -> tuple[float, float]:
        Ap = L1.T @ A @ L1
        Bp = L2 @ B @ L2.T
        return float((Ap.trace() * Bp.trace()).item()), float((Ap.diag() * Bp.diag()).sum().item())

    s_diag = (B.diag() / A.diag()).pow(0.25)
    cs_id, jq_id = eval_pair(torch.eye(D, dtype=torch.float64), torch.eye(D, dtype=torch.float64))
    cs_sq, jq_sq = eval_pair(torch.diag(s_diag), torch.diag(1.0 / s_diag))
    cs_wd, jq_wd = eval_pair(Lq, Lki)
    cs_vh, jq_vh = eval_pair(Lq_u, Lki_u)

    require(abs(cs_wd - cs_lb) / cs_lb < 1e-10, f"CS_wd={cs_wd} != lb={cs_lb}")
    require(abs(cs_vh - cs_lb) / cs_lb < 1e-10, f"CS_vh={cs_vh} != lb={cs_lb}")
    require(abs(jq_sq - jq_id) / jq_id < 1e-12, "Diag_SQ must equal Identity J_q")
    require(abs(jq_vh - jq_lb) / jq_lb < 1e-10, f"J_q(WD+VH)={jq_vh} != lb={jq_lb}")
    require(jq_wd > jq_vh and jq_id > jq_wd, "Expected strict Schur-Horn cascade J_id > J_wd > J_vh")

    print(f"  Exact Bures CS_lb={cs_lb:.6f} | Identity={cs_id:.4f}, Diag_SQ={cs_sq:.4f}, WD_CSD={cs_wd:.6f}, WD+VH={cs_vh:.6f}")
    print(f"  Exact J_q_lb     ={jq_lb:.6f} | Identity={jq_id:.6f}, Diag_SQ={jq_sq:.6f}, WD_CSD={jq_wd:.6f}, WD+VH={jq_vh:.6f} ({jq_id/jq_vh:.2f}x drop)")


def verify_dory_real_weights() -> None:
    print("=== 3. Real Dory2.0-4B-BF16 Full-Layer & L5 Quant-Unity Audit ===")
    cache_glob = str(Path.home() / ".cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/*")
    snaps = sorted(glob.glob(cache_glob))
    require(len(snaps) >= 1, "Dory2.0-4B-BF16 snapshot not found in HF cache")
    snap = Path(snaps[0])
    idx = json.loads((snap / "model.safetensors.index.json").read_text())["weight_map"]
    attn_layers = sorted({int(k.split(".")[2]) for k in idx if k.endswith(".mixer.q_proj.weight")})
    require(len(attn_layers) == 29, f"Expected 29 attention layers, got {len(attn_layers)}")

    D, H_kv, n_rep = 128, 8, 3
    all_conds: list[float] = []
    all_gains: list[float] = []
    l5_wq = None
    l5_wk = None

    for lyr in attn_layers:
        with safe_open(str(snap / idx[f"model.layers.{lyr}.mixer.q_proj.weight"]), framework="pt", device="cpu") as f:
            wq = f.get_tensor(f"model.layers.{lyr}.mixer.q_proj.weight").double()
        with safe_open(str(snap / idx[f"model.layers.{lyr}.mixer.k_proj.weight"]), framework="pt", device="cpu") as f:
            wk = f.get_tensor(f"model.layers.{lyr}.mixer.k_proj.weight").double()
        if lyr == 5:
            l5_wq = wq.float()
            l5_wk = wk.float()
        wq_kv = wq.view(H_kv, n_rep, D, -1)
        wk_kv = wk.view(H_kv, D, -1)
        for h in range(H_kv):
            sk = wk_kv[h] @ wk_kv[h].T
            for r in range(n_rep):
                sq = wq_kv[h, r] @ wq_kv[h, r].T
                cong = compute_kubo_ando_congruence(sq.unsqueeze(0), sk.unsqueeze(0), max_cond=64.0)
                Lq, Lki = cong.L_q[0], cong.L_k_inv[0]
                cs_id = math.sqrt(float((sq.trace() * sk.trace()).item()))
                cs_wd = math.sqrt(float(((Lq.T @ sq @ Lq).trace() * (Lki @ sk @ Lki.T).trace()).item()))
                all_conds.append(float(cong.cond_L[0].item()))
                all_gains.append(cs_id / cs_wd)

    require(len(all_conds) == 696, f"Expected 696 Q-KV pairs, got {len(all_conds)}")
    require(1.5 <= min(all_conds) and max(all_conds) <= 4.1, f"Unexpected condL range: {min(all_conds):.2f}..{max(all_conds):.2f}")
    print(f"  29 attn layers (696 true GQA pairs): pure-weight cond(L) in [{min(all_conds):.2f}, {max(all_conds):.2f}], CS_gain max={max(all_gains):.2f}x")

    # L5 matched GQA clustered experiment (KV heads 0,1 rep 0)
    require(l5_wq is not None and l5_wk is not None, "Missing L5 weights")
    D_in = l5_wq.shape[1]
    T, C = 512, 16
    wq_gqa = l5_wq.view(H_kv, n_rep, D, D_in)[:2, 0]
    wk_gqa = l5_wk.view(H_kv, D, D_in)[:2]

    torch.manual_seed(7)
    centers = torch.randn(C, D_in) * 1.5
    assign = torch.arange(T) % C
    x_k = centers[assign] + torch.randn(T, D_in) * 0.25
    x_q = centers[torch.arange(128) % C] + torch.randn(128, D_in) * 0.5
    q = torch.einsum("hdf,qf->hqd", wq_gqa, x_q)
    k = torch.einsum("hdf,tf->htd", wk_gqa, x_k)
    qd, kd = q.double(), k.double()
    sq = torch.einsum("hqd,hqe->hde", qd, qd) / q.shape[1]
    sk_full = torch.einsum("htd,hte->hde", kd, kd) / T
    k_c = torch.zeros_like(kd)
    for c in range(C):
        mask = assign == c
        k_c[:, mask] = kd[:, mask].mean(dim=1, keepdim=True)
    sk_intra = torch.einsum("htd,hte->hde", kd - k_c, kd - k_c) / T

    cong_i = compute_kubo_ando_congruence(sq, sk_intra, max_cond=16.0)
    cong_f = compute_kubo_ando_congruence(sq, sk_full, max_cond=16.0)
    logits_ref = torch.einsum("hqd,htd->hqt", q, k) / math.sqrt(D)
    p_ref = torch.softmax(logits_ref, dim=-1).clamp_min(1e-12)

    s_diag = (sk_full.diagonal(dim1=-2, dim2=-1) / sq.diagonal(dim1=-2, dim2=-1).clamp_min(1e-12)).pow(0.25).float()
    for name, Lq, Lki in [
        ("GQA_Identity", torch.eye(D).expand(2, D, D), torch.eye(D).expand(2, D, D)),
        ("GQA_DiagSQ", torch.diag_embed(s_diag), torch.diag_embed(1.0 / s_diag)),
        ("GQA_WD_intra", cong_i.L_q.float(), cong_i.L_k_inv.float()),
        ("GQA_WD_full", cong_f.L_q.float(), cong_f.L_k_inv.float()),
    ]:
        sqp = torch.einsum("hde,hdf,hfg->heg", Lq, sq.float(), Lq)
        skpi = torch.einsum("hde,hef,hgf->hdg", Lki, sk_intra.float(), Lki)
        skpf = torch.einsum("hde,hef,hgf->hdg", Lki, sk_full.float(), Lki)
        cs_i = float((sqp.diagonal(dim1=-2, dim2=-1).sum(-1) * skpi.diagonal(dim1=-2, dim2=-1).sum(-1)).sqrt().mean().item())
        jq_val = float((sqp.diagonal(dim1=-2, dim2=-1) * skpf.diagonal(dim1=-2, dim2=-1)).sum(-1).mean().item())
        wqp = torch.einsum("hde,hdf->hef", Lq, wq_gqa)
        wkp = torch.einsum("hde,hef->hdf", Lki, wk_gqa)
        wqq, wkq = quant_group(wqp, 4, 128, False), quant_group(wkp, 4, 128, False)
        l_hat = torch.einsum("hqd,htd->hqt", torch.einsum("hdf,qf->hqd", wqq, x_q), torch.einsum("hdf,tf->htd", wkq, x_k)) / math.sqrt(D)
        p_hat = torch.softmax(l_hat, dim=-1).clamp_min(1e-12)
        kl = float((p_ref * (p_ref.log() - p_hat.log())).sum(dim=-1).mean().item())
        mse = float(((l_hat - logits_ref) ** 2).mean().item())
        print(f"  {name:14s}: CS_intra={cs_i:5.2f} | J_q={jq_val:6.2f} | W4_g128 KL={kl:.4f} MSE={mse:.4f}")

    # L5 misaligned-subspace slice (#8518 Q1 vs K1, cos=0.1705) -> Obstruction 3 (RTN_W4 vs Stoch_W4)
    wq1 = l5_wq[D : 2 * D]
    wk1 = l5_wk[D : 2 * D]
    sq1 = (wq1.double() @ wq1.double().T).unsqueeze(0)
    sk1 = (wk1.double() @ wk1.double().T).unsqueeze(0)
    cong64 = compute_kubo_ando_congruence(sq1, sk1, max_cond=64.0)
    Lq64, Lki64 = cong64.L_q[0].float(), cong64.L_k_inv[0].float()
    Gq = Lq64.T @ sq1[0].float() @ Lq64
    _, vG = torch.linalg.eigh(Gq)
    U = vG @ walsh_hadamard(D, torch.float32)

    torch.manual_seed(0)
    for mode, stoch in [("RTN_W4_g128", False), ("Stoch_W4_g128", True)]:
        res_mode = {}
        for name, Lq, Lki in [("Identity", torch.eye(D), torch.eye(D)), ("WD_CSD_mc64", Lq64, Lki64), ("WD64+VH", Lq64 @ U, U.T @ Lki64)]:
            wqp = Lq.T @ wq1
            wkp = Lki @ wk1
            sqp, skp = wqp @ wqp.T, wkp @ wkp.T
            dwq = quant_group(wqp, 4, 128, stoch) - wqp
            dwk = quant_group(wkp, 4, 128, stoch) - wkp
            sdq, sdk = dwq @ dwq.T, dwk @ dwk.T
            diag_sum = float(((sdq.diag() * skp.diag()).sum() + (sqp.diag() * sdk.diag()).sum()).item() / D)
            full_sum = float(((sdq * skp).sum() + (sqp * sdk).sum()).item() / D)
            sdq_off = float(((sdq - torch.diag(sdq.diag())).norm() / sdq.norm()).item())
            res_mode[name] = (diag_sum, full_sum, sdq_off)
            print(f"  [{mode:13s}] {name:12s}: diag={diag_sum:.6f}, full={full_sum:.6f}, sdq_off={sdq_off:.3f}")
        if stoch:
            require(res_mode["WD64+VH"][1] < res_mode["WD_CSD_mc64"][1] < res_mode["Identity"][1], "Stoch_W4 must satisfy VH < WD < Id")
        else:
            require(res_mode["WD_CSD_mc64"][1] < res_mode["WD64+VH"][1], "RTN_W4 coherent bias makes WD < WD+VH despite lower diag")


def main() -> None:
    verify_exact_rationals()
    verify_fp64_d128()
    verify_dory_real_weights()
    print("SOP27_QUANT_UNITY_PASS")


if __name__ == "__main__":
    main()
