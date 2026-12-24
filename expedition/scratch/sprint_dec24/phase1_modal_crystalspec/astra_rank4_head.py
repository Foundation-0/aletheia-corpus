"""Astra Zero-Extra-Vocab-Read Rank-4 Late-Conditioned Shared-E_0 draft head.

Exact operators (BLUEPRINT_L2_ASTRA.md, candidate D4):

    z_i              = SiLU(A u_i)                    A in R^{z x (n_taps*h)}
    [b_i0 .. b_i3]   = reshape(C z_i, 4, h)           C in R^{(4h) x z}
    b_i0            <- b_i0 + h_i
    c(y)             = [1, tanh(F RMS(E_0[y]))]       F in R^{3 x h}
    ell_i            = E_0 h_i                        (true next-token logits)
    Z_ir             = E_0 b_ir                       (four score vectors)
    q_i(v | y)      ∝ exp(sum_r c_r(y) Z_ir[v])

Algebraic identity that buys the single E_0 HBM stream:

    E_0 (sum_r c_r(y) b_ir) == sum_r c_r(y) (E_0 b_ir)

Training may contract first (one matmul per candidate y); deployment projects
[h_i, b_i0..b_i3] through the tied E_0 in ONE pass, then contracts the stored Z
in FP32 after the discrete exit y is known. No nonlinear norm is moved through
the identity. FP16 Z storage perturbs the proposal only, never the target.

R4: zero bare asserts; explicit RuntimeError on every shape/rank violation.
"""
from __future__ import annotations

import torch
from torch import nn

from preflight_gate import require

RANK = 4


def rms(x: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
    return x * torch.rsqrt(x.pow(2).mean(dim=-1, keepdim=True) + eps)


class AstraRank4Head(nn.Module):
    def __init__(self, hidden: int, n_taps: int = 3, z_dim: int = 512,
                 rank: int = RANK, eps: float = 1e-6):
        super().__init__()
        require(hidden >= 1 and n_taps >= 1 and z_dim >= 1 and rank >= 2,
                "astra[init]: hidden/n_taps/z_dim must be >= 1 and rank >= 2")
        self.hidden = hidden
        self.n_taps = n_taps
        self.z_dim = z_dim
        self.rank = rank
        self.eps = eps
        self.A = nn.Linear(n_taps * hidden, z_dim, bias=False)
        self.C = nn.Linear(z_dim, rank * hidden, bias=False)
        self.F = nn.Linear(hidden, rank - 1, bias=False)
        nn.init.xavier_uniform_(self.A.weight)
        nn.init.xavier_uniform_(self.C.weight)
        nn.init.xavier_uniform_(self.F.weight)
        with torch.no_grad():
            self.C.weight.mul_(0.1)
            self.F.weight.mul_(0.5)

    def basis(self, u: torch.Tensor, h: torch.Tensor) -> torch.Tensor:
        """u [..., n_taps*h], h [..., h] -> b [..., rank, h] with b_0 += h."""
        require(u.shape[-1] == self.n_taps * self.hidden,
                f"astra[basis]: u dim {u.shape[-1]} != n_taps*h={self.n_taps * self.hidden}")
        require(h.shape[-1] == self.hidden,
                f"astra[basis]: h dim {h.shape[-1]} != hidden={self.hidden}")
        require(u.shape[:-1] == h.shape[:-1],
                "astra[basis]: u/h leading batch shapes differ")
        z = torch.nn.functional.silu(self.A(u))
        b = self.C(z).reshape(*h.shape[:-1], self.rank, self.hidden)
        b = b.clone()
        b[..., 0, :] = b[..., 0, :] + h
        return b

    def coeffs(self, e0_row: torch.Tensor) -> torch.Tensor:
        """c(y) = [1, tanh(F RMS(E_0[y]))]; e0_row [..., h] -> [..., rank]."""
        require(e0_row.shape[-1] == self.hidden,
                f"astra[coeffs]: E_0 row dim {e0_row.shape[-1]} != hidden={self.hidden}")
        t = torch.tanh(self.F(rms(e0_row.to(torch.float32), self.eps)))
        one = torch.ones_like(t[..., :1])
        return torch.cat([one, t], dim=-1)

    def project_once(self, E0: torch.Tensor, h: torch.Tensor,
                     b: torch.Tensor) -> tuple:
        """Deployment path: ONE E_0 read for [h, b_0..b_{r-1}].

        Returns (ell [..., V], Z [..., rank, V]). E_0 is the unchanged tied matrix.
        """
        require(E0.dim() == 2 and E0.shape[1] == self.hidden,
                f"astra[project_once]: E_0 shape {tuple(E0.shape)} != (V, {self.hidden})")
        require(b.shape[-2:] == (self.rank, self.hidden),
                f"astra[project_once]: b shape {tuple(b.shape)} != (..., {self.rank}, {self.hidden})")
        rows = torch.cat([h.unsqueeze(-2), b], dim=-2)      # [..., rank+1, h]
        proj = rows @ E0.transpose(-1, -2)                  # [..., rank+1, V]
        return proj[..., 0, :], proj[..., 1:, :]

    def contract_first_logits(self, E0: torch.Tensor, b: torch.Tensor,
                              c: torch.Tensor) -> torch.Tensor:
        """Training path: E_0 (sum_r c_r b_r), one matmul per candidate y."""
        require(c.shape[-1] == self.rank,
                f"astra[contract_first]: coeff rank {c.shape[-1]} != {self.rank} (rank mismatch)")
        require(b.shape[-2:] == (self.rank, self.hidden),
                f"astra[contract_first]: b shape {tuple(b.shape)} != (..., {self.rank}, {self.hidden})")
        mixed = (c.unsqueeze(-2) @ b).squeeze(-2)           # [..., h]
        return mixed @ E0.transpose(-1, -2)

    def projection_logits(self, Z: torch.Tensor, c: torch.Tensor) -> torch.Tensor:
        """sum_r c_r Z_r from stored scores; contract in FP32 at deployment."""
        require(c.shape[-1] == self.rank,
                f"astra[projection]: coeff rank {c.shape[-1]} != {self.rank} (rank mismatch)")
        require(Z.shape[-2] == self.rank,
                f"astra[projection]: Z rank {Z.shape[-2]} != {self.rank} (rank mismatch)")
        return (c.unsqueeze(-2) @ Z).squeeze(-2)

    def deployment_draft_logits(self, E0: torch.Tensor, h: torch.Tensor,
                                b: torch.Tensor, e0_row: torch.Tensor,
                                store_fp16: bool = True) -> torch.Tensor:
        """Project first (single E_0 stream), store Z as FP16, contract in FP32."""
        E0 = E0.to(torch.float32)
        h = h.to(torch.float32)
        b = b.to(torch.float32)
        _, Z = self.project_once(E0, h, b)
        c = self.coeffs(e0_row)
        if store_fp16:
            Z = Z.to(torch.float16).to(torch.float32)
            c = c.to(torch.float32)
        return self.projection_logits(Z, c)

    @staticmethod
    def draft_token(scores: torch.Tensor) -> int:
        """Greedy lowest-ID tie break (torch.argmax returns the first maximum)."""
        require(scores.dim() == 1, "astra[draft_token]: expected a single score vector")
        require(bool(torch.isfinite(scores).all()), "astra[draft_token]: non-finite scores")
        return int(torch.argmax(scores).item())


def identity_error(E0: torch.Tensor, b: torch.Tensor, c: torch.Tensor) -> float:
    """||E_0 (sum_r c_r b_r) - sum_r c_r (E_0 b_r)||_inf for one row (1-D tensors)."""
    require(E0.dim() == 2 and b.dim() == 2 and c.dim() == 1,
            "astra[identity]: expected E_0 (V,h), b (rank,h), c (rank,)")
    require(b.shape[0] == c.shape[0],
            f"astra[identity]: rank mismatch b={b.shape[0]} c={c.shape[0]}")
    require(E0.shape[1] == b.shape[1],
            "astra[identity]: hidden dim mismatch between E_0 and b")
    lhs = E0 @ (c @ b)
    rhs = (E0 @ b.transpose(0, 1)) @ c
    return float((lhs - rhs).detach().abs().max().item())
