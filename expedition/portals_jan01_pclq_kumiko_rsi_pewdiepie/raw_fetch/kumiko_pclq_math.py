"""
Pure PCLQ Math Utilities
========================
Implements:
  - Orthonormal 128-pt Sylvester Hadamard `get_h128_mat` & `blockwise_preapply_had_l_`
  - 1D 2-Pass Strided Rotation `Q_L = H_128 @ diag(s2) @ P_stride @ H_128` (`apply_ql_2pass`, `apply_ql_2pass_T`)
  - Exact FP64 Block-LDLQ factor `block_ldl_exact`
  - Alternating Sinkhorn RMS balancing `sinkhorn_1d`
  - Alternating Closed-Form Fisher-Weighted Scale Refit `fisher_refit_scales`
"""
from __future__ import annotations

import math
import torch

_H128_CACHE: dict[tuple[torch.device, torch.dtype], torch.Tensor] = {}


def get_h128_mat(dev: torch.device, dtype: torch.dtype = torch.float32) -> torch.Tensor:
    """Return cached orthonormal 128x128 Sylvester Hadamard matrix (H @ H.T == I)."""
    key = (dev, dtype)
    if key not in _H128_CACHE:
        H = torch.tensor([[1.0]], dtype=torch.float32)
        for _ in range(7):
            H = torch.cat([torch.cat([H, H], dim=1), torch.cat([H, -H], dim=1)], dim=0)
        H = (H / math.sqrt(128.0)).to(device=dev, dtype=dtype).contiguous()
        _H128_CACHE[key] = H
    return _H128_CACHE[key]


@torch.no_grad()
def blockwise_preapply_had_l_(X: torch.Tensor, had_k: int = 128) -> torch.Tensor:
    """In-place left-multiply blockwise orthonormal H_128 along dim 0 of [K, N]."""
    assert had_k == 128 and X.shape[0] % 128 == 0
    K, N = X.shape
    H = get_h128_mat(X.device, X.dtype)
    Xv = X.view(K // 128, 128, N)
    out = torch.matmul(H.unsqueeze(0), Xv)
    X.copy_(out.view(K, N))
    return X


@torch.no_grad()
def make_stride_perm(k: int, dev: torch.device) -> tuple[torch.Tensor, torch.Tensor]:
    """Bijective cross-block stride permutation P: [k//128, 128] -> transpose -> flatten."""
    assert k % 128 == 0
    n_blk = k // 128
    idx = torch.arange(k, device=dev).view(n_blk, 128).T.reshape(k).contiguous()
    inv = torch.empty_like(idx)
    inv[idx] = torch.arange(k, device=dev)
    return idx, inv


@torch.no_grad()
def make_s2_signs(k: int, seed: int, dev: torch.device) -> torch.Tensor:
    """Deterministic +/-1 sign vector for pass-2 Hadamard (reproducible from layer seed -> 0 bits)."""
    g = torch.Generator(device="cpu").manual_seed(int(seed) ^ 0x5A3C9E17)
    s2 = (torch.randint(0, 2, (k,), generator=g, dtype=torch.int8) * 2 - 1).to(dev, torch.float32)
    return s2


@torch.no_grad()
def apply_ql_2pass(X_kn: torch.Tensor, s2: torch.Tensor, perm: torch.Tensor) -> torch.Tensor:
    """Apply orthonormal Q_L = H_128 @ diag(s2) @ P @ H_128 to [K, N]."""
    out = X_kn.clone()
    blockwise_preapply_had_l_(out, 128)
    out = out[perm] * s2.unsqueeze(1)
    blockwise_preapply_had_l_(out, 128)
    return out


@torch.no_grad()
def apply_ql_2pass_T(X_kn: torch.Tensor, s2: torch.Tensor, inv_perm: torch.Tensor) -> torch.Tensor:
    """Apply exact inverse Q_L^T = H_128 @ P^T @ diag(s2) @ H_128 to [K, N]."""
    out = X_kn.clone()
    blockwise_preapply_had_l_(out, 128)
    out = (out * s2.unsqueeze(1))[inv_perm]
    blockwise_preapply_had_l_(out, 128)
    return out


@torch.no_grad()
def sinkhorn_1d(W_kn: torch.Tensor, n_iter: int = 6) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Alternating Sinkhorn RMS balancing for [K, N] weights."""
    K, N = W_kn.shape
    su = torch.ones(K, device=W_kn.device, dtype=torch.float32)
    sv = torch.ones(N, device=W_kn.device, dtype=torch.float32)
    W = W_kn.float()
    for _ in range(n_iter):
        su = (W / sv.unsqueeze(0)).pow(2).mean(dim=1).sqrt().clamp(min=1e-6)
        sv = (W / su.unsqueeze(1)).pow(2).mean(dim=0).sqrt().clamp(min=1e-6)
    W_bal = W / (su.unsqueeze(1) * sv.unsqueeze(0))
    return W_bal, su, sv


@torch.no_grad()
def block_ldl_exact(H_rot: torch.Tensor, blk_k: int) -> torch.Tensor:
    """Memory-safe unit-block-lower factor L (zero diagonal blocks) s.t. H_rot = L D_blk L^T."""
    k = H_rot.shape[0]
    assert k % blk_k == 0
    C = H_rot.double()
    torch.linalg.cholesky(C, out=C)
    L = torch.zeros((k, k), device=H_rot.device, dtype=torch.float32)
    eye_b = torch.eye(blk_k, device=H_rot.device, dtype=torch.float64)
    for i in range(0, k, blk_k):
        j = i + blk_k
        C_blk_inv = torch.linalg.solve_triangular(C[i:j, i:j], eye_b, upper=False)
        if j < k:
            L[j:, i:j] = (C[j:, i:j] @ C_blk_inv).float()
    del C
    return L


@torch.no_grad()
def fisher_refit_scales(
    W_orig: torch.Tensor,
    W_q: torch.Tensor,
    H: torch.Tensor,
    su: torch.Tensor,
    sv: torch.Tensor,
    rounds: int = 4,
    out_weights: torch.Tensor | None = None,
    chunk: int = 16384,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Exact alternating closed-form Hessian refit for (su, sv)."""
    dev = W_q.device
    k, n = W_q.shape
    Q = W_q.float().clone()
    su_c = su.float().to(dev).view(k, 1).clone()
    sv_c = sv.float().to(dev).view(1, n).clone()
    H_f = H.float().to(dev)
    ow = None
    if out_weights is not None:
        ow = out_weights.to(dev, torch.float32).flatten()
        ow = ow / ow.mean().clamp(min=1e-12)

    cache_hw = n <= chunk and W_orig.device == dev
    W_f = W_orig.float() if cache_hw else None
    HW = (H_f @ W_f) if cache_hw else None

    for _ in range(rounds):
        if cache_hw:
            HQ = H_f @ Q
            num = (Q * HW).sum(0)
            dn = (Q * HQ).sum(0)
        else:
            num = torch.zeros(n, device=dev)
            dn = torch.zeros(n, device=dev)
            for a in range(0, n, chunk):
                b = min(a + chunk, n)
                wc = W_orig[:, a:b].to(dev, torch.float32)
                qc = Q[:, a:b]
                num[a:b] = (qc * (H_f @ wc)).sum(0)
                dn[a:b] = (qc * (H_f @ qc)).sum(0)
        c = torch.where(dn > 1e-30, num / dn.clamp(min=1e-30), torch.ones_like(num))
        c = c.clamp(0.5, 2.0)
        Q.mul_(c.view(1, n))
        sv_c.mul_(c.view(1, n))

        if ow is not None:
            Qw = Q * ow.view(1, n)
            A = (Qw @ Q.T) * H_f
        else:
            Qw = Q
            A = (Q @ Q.T) * H_f
        A.diagonal().add_(1e-6 * A.diagonal().mean().clamp(min=1e-12))

        if cache_hw:
            b_ = (Qw * HW).sum(1)
        else:
            b_ = torch.zeros(k, device=dev)
            for a in range(0, n, chunk):
                b = min(a + chunk, n)
                wc = W_orig[:, a:b].to(dev, torch.float32)
                b_.add_((Qw[:, a:b] * (H_f @ wc)).sum(1))

        L_a, info_a = torch.linalg.cholesky_ex(A)
        if int(info_a.item()) == 0:
            r = torch.cholesky_solve(b_.unsqueeze(-1), L_a).squeeze(-1)
        else:
            r = torch.linalg.solve(A, b_)
        del L_a, A
        r = torch.where(torch.isfinite(r) & (r > 0.25) & (r < 4.0), r, torch.ones_like(r))
        Q.mul_(r.view(k, 1))
        su_c.mul_(r.view(k, 1))

    return Q, su_c, sv_c
