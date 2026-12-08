"""Exact-Q and PyTorch geometric primitives for Theta-200M U-1 shell/BlockH4 probe.

Implements:
  1. Exact-Q (fractions.Fraction) algebraic verification of:
     - BlockH4 = I_{d/4} kron (H_4 / 2) orthogonality, involution, and Parseval norm.
     - Caelis Cayley retraction on S^{d-1}(R): exact norm preservation ||z'||^2 = R^2.
     - Exact rank-2 Cayley parallel transport: <z', m'> = 0 and ||m'||^2 = ||m||^2.
     - Exact-Q wall-clock inversion ratios from Theta benchmark data.
  2. Differentiable / Riemannian PyTorch operators on S^{127}(sqrt(128)):
     - block_h4_transform: O(N) 4-lane Walsh-Hadamard butterfly.
     - project_to_shell / project_tangent.
     - cayley_retract_and_transport: singularity-free closed-form Cayley update.
     - RiemannianShellOptimizer: supports cayley_shell and blockh4_cayley_shell.

R4-hardened: zero bare asserts, zero host-path literals, clean under -I -B, -I -O -B,
and -I -B -W error.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Iterable, Sequence


def require(condition: bool, message: str) -> None:
    """Explicit invariant guard unaffected by Python -O."""
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# Exact-Q (pure stdlib Fraction) certification primitives
# ---------------------------------------------------------------------------


def q_dot(a: Sequence[Fraction], b: Sequence[Fraction]) -> Fraction:
    """Exact inner product over Q."""
    require(len(a) == len(b), f"Vector length mismatch: {len(a)} != {len(b)}")
    total = Fraction(0)
    for x, y in zip(a, b):
        total += x * y
    return total


def q_norm_sq(a: Sequence[Fraction]) -> Fraction:
    """Exact squared Euclidean norm over Q."""
    return q_dot(a, a)


def q_block_h4(vec: Sequence[Fraction]) -> list[Fraction]:
    """Apply Q_4 = I_{d/4} kron (H_4 / 2) exactly over Q."""
    n = len(vec)
    require(n > 0 and n % 4 == 0, f"BlockH4 requires length divisible by 4, got {n}")
    half = Fraction(1, 2)
    out: list[Fraction] = [Fraction(0)] * n
    for i in range(0, n, 4):
        a, b, c, d = vec[i], vec[i + 1], vec[i + 2], vec[i + 3]
        out[i] = (a + b + c + d) * half
        out[i + 1] = (a - b + c - d) * half
        out[i + 2] = (a + b - c - d) * half
        out[i + 3] = (a - b - c + d) * half
    return out


def q_cayley_retract_and_transport(
    z: Sequence[Fraction],
    v_tangent: Sequence[Fraction],
    m_tangent: Sequence[Fraction],
    eta: Fraction,
) -> tuple[list[Fraction], list[Fraction]]:
    """Exact rational Cayley retraction on S^{d-1}(R) with parallel transport.

    Given z != 0 with R^2 = ||z||^2, tangent v (<z, v> = 0), tangent m (<z, m> = 0),
    and step size eta in Q, computes:
        tau^2 = eta^2 * ||v||^2 / (4 * R^2)
        z'    = ((1 - tau^2) / (1 + tau^2)) * z - (eta / (1 + tau^2)) * v
        m'    = m + (eta * <m, v> / (R^2 * (1 + tau^2))) * (z - (eta / 2) * v)

    Algebraic identities guaranteed identically over Q:
        ||z'||^2 = ||z||^2 = R^2
        <z', m'> = 0
        ||m'||^2 = ||m||^2
    """
    n = len(z)
    require(n > 0 and len(v_tangent) == n and len(m_tangent) == n, "Dimension mismatch")
    r_sq = q_norm_sq(z)
    require(r_sq > 0, "Base point z must have positive squared norm")
    require(q_dot(z, v_tangent) == 0, "Direction v must be tangent (<z, v> == 0)")
    require(q_dot(z, m_tangent) == 0, "Momentum m must be tangent (<z, m> == 0)")

    v_sq = q_norm_sq(v_tangent)
    tau_sq = (eta * eta * v_sq) / (Fraction(4) * r_sq)
    denom = Fraction(1) + tau_sq
    c_z = (Fraction(1) - tau_sq) / denom
    c_v = -eta / denom
    z_next = [c_z * zi + c_v * vi for zi, vi in zip(z, v_tangent)]

    mv = q_dot(m_tangent, v_tangent)
    c_m = (eta * mv) / (r_sq * denom)
    half_eta = eta * Fraction(1, 2)
    m_next = [
        mi + c_m * (zi - half_eta * vi)
        for mi, zi, vi in zip(m_tangent, z, v_tangent)
    ]
    return z_next, m_next


def certify_exact_q_algebra() -> dict[str, object]:
    """Run exact-Q algebraic certification of BlockH4, Cayley retraction, and wall-clock ratios."""
    # 1. Exact BlockH4 involution & Parseval norm on d=128 witness
    z_test = [Fraction(((k * 7 + 3) % 11) - 5, 3) for k in range(128)]
    hz = q_block_h4(z_test)
    hhz = q_block_h4(hz)
    require(hhz == z_test, "BlockH4 involution failed")
    require(q_norm_sq(hz) == q_norm_sq(z_test), "BlockH4 Parseval norm failed")

    # 2. Exact Cayley retraction & parallel transport on S^{127}(sqrt(128))
    # Point z = (+1, -1, +1, -1, ...) has exact ||z||^2 = 128 in Q!
    z0 = [Fraction(1 if (k % 2 == 0) else -1) for k in range(128)]
    require(q_norm_sq(z0) == Fraction(128), "Exact sphere witness norm^2 must equal 128")
    # Build two distinct nonzero vectors strictly orthogonal to z0
    v0 = [
        Fraction((k // 2) + 1, 7) if (k % 4 in (0, 1)) else Fraction(-((k // 2) + 1), 7)
        for k in range(128)
    ]
    # Enforce exact <z0, v0> = 0 by pairwise cancellation on blocks of 2:
    # Since z0[2j]=+1, z0[2j+1]=-1, setting v0[2j]=v0[2j+1]=a_j guarantees <z0, v0> = 0!
    v0 = [Fraction((k // 2) - 31, 5) for k in range(128)]
    m0 = [Fraction(((k // 2) * 3) % 13 - 6, 4) for k in range(128)]
    require(q_dot(z0, v0) == 0, "Constructed v0 not tangent")
    require(q_dot(z0, m0) == 0, "Constructed m0 not tangent")

    # Apply BlockH4 in tangent space and re-project to check composition in Q
    hv = q_block_h4(v0)
    proj_coeff = q_dot(z0, hv) / Fraction(128)
    v_bh4 = [hvi - proj_coeff * zi for hvi, zi in zip(hv, z0)]
    require(q_dot(z0, v_bh4) == 0, "Projected BlockH4 tangent failed orthogonality")

    eta = Fraction(3, 100)
    z1, m1 = q_cayley_retract_and_transport(z0, v_bh4, m0, eta)
    require(q_norm_sq(z1) == Fraction(128), "Cayley retraction broke ||z||^2 == 128")
    require(q_dot(z1, m1) == 0, "Cayley transport broke tangency <z', m'> == 0")
    require(q_norm_sq(m1) == q_norm_sq(m0), "Cayley transport broke ||m'||^2 == ||m||^2")

    # 3. Exact-Q verification of Theta wall-clock inversion ratios (Portal 3)
    # 200M-shell: 2822 steps vs tuned Adam 5804 steps at 4x..6x step cost
    wc_200m_shell_low = Fraction(2822 * 4, 5804)
    wc_200m_shell_high = Fraction(2822 * 6, 5804)
    wc_200m_plain_low = Fraction(3534 * 4, 5804)
    wc_200m_plain_high = Fraction(3534 * 6, 5804)
    wc_3b_cnn = Fraction(3766 * 40, 5804)
    wc_3b_vit = Fraction(2540 * 40, 3060)
    require(wc_200m_shell_low == Fraction(2822, 1451), "Wall-clock 200M-shell low mismatch")
    require(wc_200m_shell_high == Fraction(4233, 1451), "Wall-clock 200M-shell high mismatch")

    return {
        "block_h4_d128_involutive": True,
        "block_h4_d128_parseval_norm_sq": str(q_norm_sq(hz)),
        "cayley_s127_norm_sq_exact": str(q_norm_sq(z1)),
        "cayley_transport_inner_product_exact": str(q_dot(z1, m1)),
        "cayley_transport_norm_sq_preserved": q_norm_sq(m1) == q_norm_sq(m0),
        "wall_clock_ratios_exact_q": {
            "theta_200m_shell_cnn_4x": f"{wc_200m_shell_low.numerator}/{wc_200m_shell_low.denominator}",
            "theta_200m_shell_cnn_6x": f"{wc_200m_shell_high.numerator}/{wc_200m_shell_high.denominator}",
            "theta_200m_plain_cnn_4x": f"{wc_200m_plain_low.numerator}/{wc_200m_plain_low.denominator}",
            "theta_200m_plain_cnn_6x": f"{wc_200m_plain_high.numerator}/{wc_200m_plain_high.denominator}",
            "theta_3b_plain_cnn_40x": f"{wc_3b_cnn.numerator}/{wc_3b_cnn.denominator}",
            "theta_3b_plain_vit_40x": f"{wc_3b_vit.numerator}/{wc_3b_vit.denominator}",
        },
    }


# ---------------------------------------------------------------------------
# PyTorch operators (imported lazily so pure-Q checks stay stdlib-only)
# ---------------------------------------------------------------------------


def block_h4_transform(x: "torch.Tensor") -> "torch.Tensor":
    """Apply exact involutive orthogonal Q_4 = I_{d/4} kron (H_4 / 2) along last dim."""
    import torch

    require(x.shape[-1] > 0 and x.shape[-1] % 4 == 0, f"Last dim {x.shape[-1]} not divisible by 4")
    v = x.reshape(*x.shape[:-1], x.shape[-1] // 4, 4)
    a = v[..., 0]
    b = v[..., 1]
    c = v[..., 2]
    d = v[..., 3]
    out = torch.stack(
        (
            a + b + c + d,
            a - b + c - d,
            a + b - c - d,
            a - b - c + d,
        ),
        dim=-1,
    ) * 0.5
    return out.reshape_as(x)


def project_to_shell(z: "torch.Tensor", radius: float | None = None) -> "torch.Tensor":
    """Radially project each token vector along last dim onto S^{d-1}(radius)."""
    import torch
    import torch.nn.functional as F

    r = math.sqrt(float(z.shape[-1])) if radius is None else float(radius)
    require(r > 0.0 and math.isfinite(r), f"Invalid shell radius: {r}")
    return r * F.normalize(z, dim=-1, eps=1e-12)


def project_tangent(z: "torch.Tensor", u: "torch.Tensor", radius: float | None = None) -> "torch.Tensor":
    """Project ambient vector u onto T_z S^{d-1}(R): u - (<z, u> / R^2) z."""
    r = math.sqrt(float(z.shape[-1])) if radius is None else float(radius)
    r_sq = r * r
    dot = (z * u).sum(dim=-1, keepdim=True)
    return u - (dot / r_sq) * z


def cayley_retract_and_transport(
    z: "torch.Tensor",
    v_tangent: "torch.Tensor",
    m_tangent: "torch.Tensor | None",
    step_size: float,
    radius: float | None = None,
) -> tuple["torch.Tensor", "torch.Tensor | None"]:
    """Closed-form O(d) Cayley retraction on S^{d-1}(R) with exact parallel transport.

    Operates token-wise along the last dimension in float32 for numerical stability.
    """
    r = math.sqrt(float(z.shape[-1])) if radius is None else float(radius)
    r_sq = r * r
    eta = float(step_size)

    z32 = z.float()
    v32 = project_tangent(z32, v_tangent.float(), r)
    v_sq = (v32 * v32).sum(dim=-1, keepdim=True)
    tau_sq = (eta * eta) * v_sq / (4.0 * r_sq)
    denom = 1.0 + tau_sq

    z_next = ((1.0 - tau_sq) / denom) * z32 - (eta / denom) * v32
    # Single renormalization guard against long-horizon float32 rounding drift (<1e-6)
    z_next = project_to_shell(z_next, r)

    m_next = None
    if m_tangent is not None:
        m32 = project_tangent(z32, m_tangent.float(), r)
        mv = (m32 * v32).sum(dim=-1, keepdim=True)
        coeff = (eta * mv) / (r_sq * denom)
        m_next = m32 + coeff * (z32 - (0.5 * eta) * v32)
        m_next = project_tangent(z_next, m_next, r)
        m_next = m_next.to(dtype=m_tangent.dtype)

    return z_next.to(dtype=z.dtype), m_next


@dataclass
class ShellOptimizerConfig:
    """Configuration for Riemannian shell optimization on S^{127}(sqrt(128))."""

    mode: str  # "cayley_shell" | "blockh4_cayley_shell"
    lr: float = 0.05
    betas: tuple[float, float] = (0.9, 0.999)
    eps: float = 1e-8
    radius: float | None = None
    max_angle_rad: float = 1.0  # Trust-region cap on per-token step angle


class RiemannianShellOptimizer:
    """Riemannian Adam on S^{d-1}(R) via Caelis Cayley retraction + optional BlockH4 prewhitening."""

    def __init__(self, params: Iterable["torch.Tensor"], cfg: ShellOptimizerConfig) -> None:
        require(
            cfg.mode in ("cayley_shell", "blockh4_cayley_shell"),
            f"Unsupported mode: {cfg.mode}",
        )
        require(cfg.lr > 0.0 and math.isfinite(cfg.lr), f"Invalid lr: {cfg.lr}")
        self.params = list(params)
        require(len(self.params) > 0, "Optimizer received empty parameter list")
        self.cfg = cfg
        self.step_count = 0
        self.state: dict[int, dict[str, "torch.Tensor"]] = {}

    def zero_grad(self, set_to_none: bool = True) -> None:
        for p in self.params:
            if p.grad is not None:
                if set_to_none:
                    p.grad = None
                else:
                    p.grad.zero_()

    def step(self) -> None:
        import torch

        self.step_count += 1
        beta1, beta2 = self.cfg.betas
        bc1 = 1.0 - (beta1 ** self.step_count)
        bc2 = 1.0 - (beta2 ** self.step_count)

        with torch.no_grad():
            for idx, p in enumerate(self.params):
                if p.grad is None:
                    continue
                r = (
                    math.sqrt(float(p.shape[-1]))
                    if self.cfg.radius is None
                    else float(self.cfg.radius)
                )
                z = project_to_shell(p.data.float(), r)
                g_tan = project_tangent(z, p.grad.data.float(), r)

                st = self.state.get(idx)
                if st is None:
                    st = {
                        "m": torch.zeros_like(z),
                        "v": torch.zeros_like(z),
                    }
                    self.state[idx] = st

                if self.cfg.mode == "blockh4_cayley_shell":
                    # Prewhiten tangent gradient in the exact involutive BlockH4 spectral basis
                    g_h = block_h4_transform(g_tan)
                    v_h = st["v"]
                    v_h.mul_(beta2).addcmul_(g_h, g_h, value=1.0 - beta2)
                    v_hat_sqrt = (v_h / bc2).sqrt().add_(self.cfg.eps)

                    # Parallel-transported first moment in tangent space, preconditioned by Q4^T D^{-1/2} Q4
                    m_tan = st["m"]
                    m_tan.mul_(beta1).add_(g_tan, alpha=1.0 - beta1)
                    m_tan = project_tangent(z, m_tan, r)
                    m_h = block_h4_transform(m_tan / bc1)
                    u_ambient = block_h4_transform(m_h / v_hat_sqrt)
                    u_tan = project_tangent(z, u_ambient, r)
                else:
                    # Standard Riemannian Adam in tangent space with Cayley parallel transport
                    v_e = st["v"]
                    v_e.mul_(beta2).addcmul_(g_tan, g_tan, value=1.0 - beta2)
                    v_hat_sqrt = (v_e / bc2).sqrt().add_(self.cfg.eps)

                    m_tan = st["m"]
                    m_tan.mul_(beta1).add_(g_tan, alpha=1.0 - beta1)
                    m_tan = project_tangent(z, m_tan, r)
                    u_tan = project_tangent(z, (m_tan / bc1) / v_hat_sqrt, r)

                # Smooth trust-region norm clip so per-token geodesic step <= max_angle_rad
                max_step_norm = (2.0 * r * math.tan(0.5 * self.cfg.max_angle_rad)) / max(
                    self.cfg.lr, 1e-12
                )
                u_norm = u_tan.norm(dim=-1, keepdim=True).clamp(min=1e-12)
                scale = (max_step_norm / u_norm).clamp(max=1.0)
                u_tan = u_tan * scale

                z_next, m_next = cayley_retract_and_transport(
                    z, u_tan, m_tan, self.cfg.lr, r
                )
                p.data.copy_(z_next.to(dtype=p.dtype))
                require(m_next is not None, "Cayley transport unexpectedly returned None")
                st["m"] = m_next


if __name__ == "__main__":
    import json

    receipt = certify_exact_q_algebra()
    print(json.dumps(receipt, indent=2, sort_keys=True))
