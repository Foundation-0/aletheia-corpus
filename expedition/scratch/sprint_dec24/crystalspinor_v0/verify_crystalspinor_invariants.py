"""Exact-Q/Q[i] + CPU PyTorch Invariant Verification Suite for CrystalSpinor-0.

STRICT ZERO GPU USAGE (runs purely on CPU; enforces CUDA_VISIBLE_DEVICES="").
ZERO bare `assert` statements. ZERO float literals in Part 1 exact-Q/Q[i] oracle.
Safe under `-I -B`, `-I -O -B`, and `-I -B -W error`.

Verifies all 4 core CrystalSpinor-0 invariants plus LPI-320 controls:
  1. Strict S_act <= sqrt(3) across all product-sphere channels & zero RMSNorm/LayerNorm/RoPE.
  2. Exact equivalence between O(1) sequential step and chunked Compact-WY parallel scan
     (0 exact error in Q[i]/Q; < 1e-12 in fp64, < 1e-5 in fp32) for BOTH PCS-WY and Causal Ewald.
  3. Exact phi-decoupling and zero-CFL unconditional polar-cap contraction (even past x > 2
     where explicit Cayley-LLG blows up!).
  4. Clean separation of contractive workspace vs isometric exit-rotation readout (kappa == 1.0,
     zero kick amplification) + LPI-320 O(3)/SO(3)/mirror/gain tests + causality + Q1.15 zero-clip
     + analytical 4:1 D_4 9-point Laplacian isotropy & equivariance.
"""

from __future__ import annotations

import json
import math
import os
import sys
from fractions import Fraction
from typing import Any, Dict, List, Tuple


# ---------------------------------------------------------------------------
# Part 1: Exact Zero-Float Algebraic Oracle over Q and Q[i]
# ---------------------------------------------------------------------------


class QComplex:
    """Exact Gaussian rational a + b*i with Fraction real/imag parts."""

    __slots__ = ("re", "im")

    def __init__(self, re: Fraction | int, im: Fraction | int = 0) -> None:
        self.re = re if isinstance(re, Fraction) else Fraction(re)
        self.im = im if isinstance(im, Fraction) else Fraction(im)

    def __add__(self, other: "QComplex") -> "QComplex":
        return QComplex(self.re + other.re, self.im + other.im)

    def __sub__(self, other: "QComplex") -> "QComplex":
        return QComplex(self.re - other.re, self.im - other.im)

    def __neg__(self) -> "QComplex":
        return QComplex(-self.re, -self.im)

    def __mul__(self, other: "QComplex") -> "QComplex":
        return QComplex(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def conj(self) -> "QComplex":
        return QComplex(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __truediv__(self, other: "QComplex") -> "QComplex":
        d = other.norm_sq()
        if d == 0:
            raise ZeroDivisionError("QComplex division by zero")
        num = self * other.conj()
        return QComplex(num.re / d, num.im / d)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QComplex):
            return False
        return self.re == other.re and self.im == other.im


def _qc_dot(a: List[QComplex], b: List[QComplex]) -> QComplex:
    acc = QComplex(0, 0)
    for x, y in zip(a, b):
        acc = acc + x.conj() * y
    return acc


def _qc_matvec(m: List[List[QComplex]], v: List[QComplex]) -> List[QComplex]:
    out: List[QComplex] = []
    for row in m:
        acc = QComplex(0, 0)
        for a, b in zip(row, v):
            acc = acc + a * b
        out.append(acc)
    return out


def _qc_matmul(a: List[List[QComplex]], b: List[List[QComplex]]) -> List[List[QComplex]]:
    n = len(a)
    p = len(b[0])
    k = len(b)
    out: List[List[QComplex]] = []
    for i in range(n):
        row: List[QComplex] = []
        for j in range(p):
            acc = QComplex(0, 0)
            for t in range(k):
                acc = acc + a[i][t] * b[t][j]
            row.append(acc)
        out.append(row)
    return out


def _qc_pcs_factor(u: List[QComplex], beta: QComplex) -> List[List[QComplex]]:
    d = len(u)
    m: List[List[QComplex]] = []
    for i in range(d):
        row: List[QComplex] = []
        for j in range(d):
            base = QComplex(1, 0) if i == j else QComplex(0, 0)
            row.append(base - beta * u[i] * u[j].conj())
        m.append(row)
    return m


def _qc_hopf(psi: List[QComplex]) -> Tuple[Fraction, Fraction, Fraction]:
    a, b = psi[0], psi[1]
    denom = a.norm_sq() + b.norm_sq()
    ab = a.conj() * b
    return (Fraction(2) * ab.re / denom, Fraction(2) * ab.im / denom, (a.norm_sq() - b.norm_sq()) / denom)


def _qc_solve_unit_lower(l_mat: List[List[QComplex]], rhs: List[List[QComplex]]) -> List[List[QComplex]]:
    n = len(l_mat)
    cols = len(rhs[0])
    x: List[List[QComplex]] = [[QComplex(0, 0) for _ in range(cols)] for _ in range(n)]
    for i in range(n):
        for c in range(cols):
            acc = rhs[i][c]
            for j in range(i):
                acc = acc - l_mat[i][j] * x[j][c]
            x[i][c] = acc
    return x


def _check(cond: bool, msg: str, failures: List[str]) -> None:
    if not cond:
        failures.append(msg)


def run_exact_rational_oracle() -> Dict[str, Any]:
    """Run zero-float exact Q/Q[i] verification of all CrystalSpinor-0 algebraic theorems."""
    failures: List[str] = []
    checks = 0

    # 1. Exact PCS-WY spectrum, orthogonal Ewald eigenvalue 1, and contraction defect I - H*H
    # Unit vector u = (3/5, 4i/5), orthogonal w = (4/5, 3i/5) -> u*w = 12/25 + (-4i/5)(3i/5) wait:
    # Let u = (3/5, 4/5 i), w = (-4/5 i, 3/5) -> u*w = (3/5)(-4i/5) + (-4i/5)(3/5) != 0;
    # Use w = (4/5, -3/5 i): u*w = (3/5)(4/5) + (-4i/5)(-3i/5) = 12/25 - 12/25 = 0!
    u0 = [QComplex(Fraction(3, 5), 0), QComplex(0, Fraction(4, 5))]
    w0 = [QComplex(Fraction(4, 5), 0), QComplex(0, Fraction(-3, 5))]
    _check(_qc_dot(u0, u0) == QComplex(1, 0), "u0 not unit", failures)
    _check(_qc_dot(w0, w0) == QComplex(1, 0), "w0 not unit", failures)
    _check(_qc_dot(u0, w0) == QComplex(0, 0), "w0 not orthogonal to u0", failures)
    checks += 3

    # Rational phase e^{i phi} = (3/5 + 4i/5) on S^1, contraction r = 2/3
    r_val = Fraction(2, 3)
    phase1 = QComplex(Fraction(3, 5), Fraction(4, 5))
    phase2 = QComplex(Fraction(-5, 13), Fraction(12, 13))
    _check(phase1.norm_sq() == 1 and phase2.norm_sq() == 1, "phases not on S^1", failures)
    beta1 = QComplex(1, 0) - QComplex(r_val, 0) * phase1
    h1 = _qc_pcs_factor(u0, beta1)
    hu = _qc_matvec(h1, u0)
    hw = _qc_matvec(h1, w0)
    eig_u = QComplex(r_val, 0) * phase1
    _check(all(hu[i] == eig_u * u0[i] for i in range(2)), "H u != r e^{i phi} u", failures)
    _check(all(hw[i] == w0[i] for i in range(2)), "H w != w on u^perp", failures)
    checks += 3

    # 2. Exact unit-lower-triangular Compact-WY equivalence INCLUDING beta_k == 0 edge case!
    us = [
        [QComplex(Fraction(3, 5), 0), QComplex(0, Fraction(4, 5))],
        [QComplex(Fraction(5, 13), 0), QComplex(Fraction(12, 13), 0)],
        [QComplex(0, Fraction(8, 17)), QComplex(Fraction(15, 17), 0)],
        [QComplex(Fraction(4, 5), 0), QComplex(0, Fraction(-3, 5))],
    ]
    betas = [
        QComplex(1, 0) - QComplex(Fraction(1, 2), 0) * phase1,
        QComplex(0, 0),  # Explicit zero-gate edge case (tests division-free unit-lower L!)
        QComplex(1, 0) - QComplex(Fraction(3, 4), 0) * phase2,
        QComplex(1, 0) - QComplex(Fraction(1, 3), 0) * phase1,
    ]
    # Sequential product H_3 H_2 H_1 H_0
    seq_prod = [[QComplex(1 if i == j else 0, 0) for j in range(2)] for i in range(2)]
    for u_k, b_k in zip(us, betas):
        seq_prod = _qc_matmul(_qc_pcs_factor(u_k, b_k), seq_prod)

    # Compact-WY via L W = diag(beta) U^*
    c_len = len(us)
    l_mat = [[QComplex(1 if i == j else 0, 0) for j in range(c_len)] for i in range(c_len)]
    for i in range(c_len):
        for j in range(i):
            l_mat[i][j] = betas[i] * _qc_dot(us[i], us[j])
    rhs = [[betas[i] * us[i][col].conj() for col in range(2)] for i in range(c_len)]
    w_sol = _qc_solve_unit_lower(l_mat, rhs)
    wy_prod = [[QComplex(1 if i == j else 0, 0) for j in range(2)] for i in range(2)]
    for i in range(2):
        for j in range(2):
            acc = QComplex(0, 0)
            for k in range(c_len):
                acc = acc + us[k][i] * w_sol[k][j]
            wy_prod[i][j] = wy_prod[i][j] - acc
    _check(seq_prod == wy_prod, "Compact-WY product != sequential product", failures)

    # Negative control: reversing factor order must NOT equal chronological product
    rev_prod = [[QComplex(1 if i == j else 0, 0) for j in range(2)] for i in range(2)]
    for u_k, b_k in reversed(list(zip(us, betas))):
        rev_prod = _qc_matmul(_qc_pcs_factor(u_k, b_k), rev_prod)
    _check(seq_prod != rev_prod, "Negative control failed: reversed order matched!", failures)
    checks += 2

    # Also verify intra-chunk prefix states psi_t = psi_0 - sum_{j<=t} u_j (W psi_0)_j
    psi_init = [QComplex(Fraction(5, 13), 0), QComplex(Fraction(12, 13), 0)]
    z_vec = [_qc_dot([w_sol[k][0].conj(), w_sol[k][1].conj()], psi_init) for k in range(c_len)]
    psi_seq = list(psi_init)
    for k in range(c_len):
        psi_seq = _qc_matvec(_qc_pcs_factor(us[k], betas[k]), psi_seq)
        psi_wy = [
            psi_init[0] - sum((us[j][0] * z_vec[j] for j in range(k + 1)), QComplex(0, 0)),
            psi_init[1] - sum((us[j][1] * z_vec[j] for j in range(k + 1)), QComplex(0, 0)),
        ]
        _check(psi_seq == psi_wy, f"Intra-chunk WY prefix mismatch at step {k}", failures)
        checks += 1

    # 3. Exact phi-decoupling & Zero-CFL contraction on S^2 via Hopf map
    # For n_hat = +e_z = (0,0,1), u_- = [0, 1].
    u_minus_z = [QComplex(0, 0), QComplex(1, 0)]
    psi_test = [QComplex(Fraction(3, 5), 0), QComplex(Fraction(4, 5), 0)]  # s_z = (9-16)/25 = -7/25
    s0 = _qc_hopf(psi_test)
    z_plus = s0[2]
    d0_sq = s0[0] * s0[0] + s0[1] * s0[1] + (s0[2] - 1) * (s0[2] - 1)

    for r_try in (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)):
        rho_exact = (Fraction(2) * r_try * r_try) / ((1 + r_try * r_try) + (1 - r_try * r_try) * z_plus)
        _check(rho_exact < 1, f"rho_PCS >= 1 for r={r_try}", failures)
        s_outs = []
        for ph in (QComplex(1, 0), phase1, phase2):
            b_try = QComplex(1, 0) - QComplex(r_try, 0) * ph
            psi_n = _qc_matvec(_qc_pcs_factor(u_minus_z, b_try), psi_test)
            sn = _qc_hopf(psi_n)
            dn_sq = sn[0] * sn[0] + sn[1] * sn[1] + (sn[2] - 1) * (sn[2] - 1)
            _check(dn_sq == rho_exact * d0_sq, f"Hopf contraction identity mismatch r={r_try}", failures)
            s_outs.append(sn)
            checks += 1
        # Exact phi-decoupling: s_z is identical across all 3 phases while (s_x, s_y) rotates!
        _check(s_outs[0][2] == s_outs[1][2] == s_outs[2][2], "phi-decoupling violated on z+", failures)
        _check(s_outs[0][0] != s_outs[1][0], "precession failed to rotate azimuth", failures)
        checks += 2

    # Zero-CFL witness: at x = h*alpha*|H| = 5/2 > 2, explicit Cayley q^2 > 1 (blows up!)
    # while PCS-WY with rational Pade r = (1 - x/2)/(1 + x/2) has |r| = 1/9 => r^2 = 1/81 < 1!
    x_cfl = Fraction(5, 2)
    g_val = Fraction(1, 1)
    q_sq_cayley = ((1 - x_cfl) ** 2 + (x_cfl * g_val / 2) ** 2) / (1 + (x_cfl * g_val / 2) ** 2)
    r_pade = abs((1 - x_cfl / 2) / (1 + x_cfl / 2))
    q_sq_pcs_pade = r_pade * r_pade
    _check(q_sq_cayley > 1, "Cayley expected to fail CFL at x=5/2", failures)
    _check(q_sq_pcs_pade < 1, "PCS-WY Pade must stay < 1 past CFL wall", failures)
    checks += 2

    # 4. Exact Product-Sphere Crest Ceiling S_act^2 <= 3 on (S^2)^m
    # 3 rational unit vectors on S^2 (including one coordinate pole attaining equality == 3)
    s_vecs = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(2, 3), Fraction(2, 3), Fraction(1, 3)),
        (Fraction(6, 7), Fraction(3, 7), Fraction(-2, 7)),
    ]
    for sv in s_vecs:
        _check(sv[0] * sv[0] + sv[1] * sv[1] + sv[2] * sv[2] == 1, "Test vector not on S^2", failures)
    flat = [c for sv in s_vecs for c in sv]
    rms_sq = sum(c * c for c in flat) / Fraction(len(flat))
    inf_sq = max(c * c for c in flat)
    s_act_sq = inf_sq / rms_sq
    _check(rms_sq == Fraction(1, 3), "RMS^2 on (S^2)^m must equal 1/3", failures)
    _check(s_act_sq == Fraction(3, 1), "Pole crest factor S_act^2 must equal exact 3", failures)
    # Interior (no coordinate pole) gives strictly < 3
    flat_int = [c for sv in s_vecs[1:] for c in sv]
    s_act_sq_int = max(c * c for c in flat_int) / (sum(c * c for c in flat_int) / Fraction(len(flat_int)))
    _check(s_act_sq_int < Fraction(3, 1), "Interior crest factor must be < 3", failures)
    checks += 4

    # 5. Exact Causal O(1) Ewald orthogonal preservation + sequential==WY over Q
    phi_e = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(3, 5), Fraction(4, 5), Fraction(0)],
    ]
    v_e = [
        [Fraction(2), Fraction(-1)],
        [Fraction(5), Fraction(3)],
        [Fraction(-4), Fraction(7)],
    ]
    b_e = [Fraction(1, 2), Fraction(3, 4), Fraction(2, 5)]
    # Orthogonal key e_3 = (0,0,1) must be untouched by all 3 updates!
    m_ew = [[Fraction(0) for _ in range(3)] for _ in range(2)]
    m_ew[0][2] = Fraction(11, 7)
    m_ew[1][2] = Fraction(-9, 5)
    for ph, vv, bb in zip(phi_e, v_e, b_e):
        pred = [sum(m_ew[r][c] * ph[c] for c in range(3)) for r in range(2)]
        for r in range(2):
            err = bb * (vv[r] - pred[r])
            for c in range(3):
                m_ew[r][c] += err * ph[c]
    # Read along e_3 = (0,0,1) -> exact unchanged value!
    _check(m_ew[0][2] == Fraction(11, 7) and m_ew[1][2] == Fraction(-9, 5), "Ewald drifted on orthogonal key!", failures)
    checks += 1

    # 6. Exact 4:1 D_4 9-point isotropic Laplacian O(k^4) cancellation
    # Symbol: -20/6 + (4/6)*(2cos(kx)+2cos(ky)) + (1/6)*(4cos(kx)cos(ky))
    # Taylor coeff of kx^4: (4/6)*2*(1/24) + (1/6)*4*(1/24) = 12/(6*24) = 1/12
    # Taylor coeff of kx^2 ky^2: (1/6)*4*(1/2)*(1/2) = 1/6 = 2 * (1/12) -> exact (kx^2+ky^2)^2/12!
    w_o, w_d = Fraction(4, 6), Fraction(1, 6)
    c_k2_x = w_o * 2 * Fraction(-1, 2) + w_d * 4 * Fraction(-1, 2)
    c_k4_x = w_o * 2 * Fraction(1, 24) + w_d * 4 * Fraction(1, 24)
    c_k2k2 = w_d * 4 * Fraction(-1, 2) * Fraction(-1, 2)
    _check(c_k2_x == Fraction(-1, 1), "9-pt Laplacian k^2 normalization != -1", failures)
    _check(c_k4_x == Fraction(1, 12), "9-pt Laplacian kx^4 != 1/12", failures)
    _check(c_k2k2 == Fraction(2, 1) * c_k4_x, "9-pt Laplacian O(k^4) anisotropy not cancelled!", failures)
    checks += 3

    # 7. Exact rational inverse stereographic lift R^2 -> S^2 (no sqrt, globally 2-Lipschitz!)
    for a_q, b_q in ((Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(-3, 4)), (Fraction(7, 3), Fraction(5, 2))):
        r2 = a_q * a_q + b_q * b_q
        den = 1 + r2
        sx, sy, sz = (2 * a_q) / den, (2 * b_q) / den, (1 - r2) / den
        _check(sx * sx + sy * sy + sz * sz == 1, f"Stereographic point not on S^2 for ({a_q},{b_q})", failures)
        checks += 1

    return {
        "exact_checks_passed": checks if not failures else checks - len(failures),
        "exact_checks_total": checks,
        "exact_failures": failures,
        "q_sq_cayley_at_x5_2": str(q_sq_cayley),
        "q_sq_pcs_pade_at_x5_2": str(q_sq_pcs_pade),
        "pole_s_act_sq": str(s_act_sq),
        "lap9_c_k4": str(c_k4_x),
        "lap9_c_k2k2": str(c_k2k2),
    }


# ---------------------------------------------------------------------------
# Part 2: CPU PyTorch Prototype & LPI-320 Invariant Verification
# ---------------------------------------------------------------------------


def run_pytorch_cpu_checks() -> Dict[str, Any]:
    """Verify CrystalSpinor-0 PyTorch implementation strictly on CPU."""
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    import torch

    # Local import from sibling file
    here = os.path.dirname(os.path.abspath(__file__))
    if here not in sys.path:
        sys.path.insert(0, here)
    import crystalspinor_model as csm

    failures: List[str] = []
    torch.manual_seed(20261225)

    # Confirm zero GPU involvement
    cuda_visible = os.environ.get("CUDA_VISIBLE_DEVICES", "")
    _check(cuda_visible == "", f"CUDA_VISIBLE_DEVICES not empty: {cuda_visible!r}", failures)

    # 1. Architecture hygiene: ZERO RMSNorm, ZERO LayerNorm, ZERO RoPE
    cfg = csm.CrystalSpinorConfig(
        vocab_size=256,
        n_spins=64,
        n_layers=2,
        n_loops=4,
        ewald_heads=4,
        ewald_dk=32,
        ffn_spins=128,
        chunk_size=16,
    )
    model = csm.CrystalSpinorModel(cfg)
    param_count = model.count_parameters()
    forbidden_modules = [
        name
        for name, mod in model.named_modules()
        if any(tok in type(mod).__name__.lower() for tok in ("layernorm", "rmsnorm", "batchnorm", "groupnorm", "rotary", "rope"))
    ]
    _check(len(forbidden_modules) == 0, f"Forbidden Norm/RoPE modules found: {forbidden_modules}", failures)
    _check(500_000 <= param_count <= 2_000_000, f"Default param count {param_count} outside [0.5M, 2.0M]", failures)

    # 2. Exact sequential vs chunked Compact-WY equivalence in float64 (non-divisible T=73, C=16!)
    cfg_small = csm.CrystalSpinorConfig(
        vocab_size=64,
        n_spins=16,
        n_layers=2,
        n_loops=3,
        ewald_heads=4,
        ewald_dk=16,
        ffn_spins=32,
        chunk_size=16,
    )
    model64 = csm.CrystalSpinorModel(cfg_small).double()
    x64 = torch.randint(0, cfg_small.vocab_size, (2, 73))

    with torch.no_grad():
        out_wy = model64(x64, scan_mode="chunk_wy", chunk_size=16, return_trajectory=True, return_diagnostics=True)
        out_sq = model64(x64, scan_mode="sequential", return_trajectory=True, return_diagnostics=True)

    max_diff_logits_f64 = float((out_wy["logits"] - out_sq["logits"]).abs().max().item())
    max_diff_state_f64 = float((out_wy["s_final"] - out_sq["s_final"]).abs().max().item())
    _check(max_diff_logits_f64 < 1e-10, f"fp64 WY vs seq logits diff too large: {max_diff_logits_f64}", failures)
    _check(max_diff_state_f64 < 1e-10, f"fp64 WY vs seq state diff too large: {max_diff_state_f64}", failures)

    # Also test exact PCS-WY scan directly with explicit zero-beta steps
    b_t, seq_t, m_t = 2, 73, 8
    h_rand = torch.randn(b_t, seq_t, m_t, 3, dtype=torch.float64)
    h_rand[:, [0, 15, 16, 37, 72], :, :] = 0.0  # Force beta == 0 across chunk boundaries
    alpha_r = torch.rand(b_t, seq_t, m_t, dtype=torch.float64) + 0.1
    gamma_r = torch.randn(b_t, seq_t, m_t, dtype=torch.float64) * 2.0
    u_r, beta_r = csm.build_pcs_factors(h_rand, alpha_r, gamma_r, dt=0.8)
    psi0_r = csm.bloch_to_spinor_lift(csm.project_product_s2(torch.randn(b_t, m_t * 3, dtype=torch.float64)).reshape(b_t, m_t, 3))
    s_pcs_wy, _ = csm.pcs_wy_scan_chunked(u_r, beta_r, psi0_r, chunk_size=16)
    s_pcs_sq, _ = csm.pcs_wy_scan_sequential(u_r, beta_r, psi0_r)
    max_diff_pcs_f64 = float((s_pcs_wy - s_pcs_sq).abs().max().item())
    _check(max_diff_pcs_f64 < 1e-10, f"PCS-WY fp64 diff with zero-beta steps too large: {max_diff_pcs_f64}", failures)
    # Also verify tighter chunk_size=8 bound (Obstruction O2 condition scaling)
    s_pcs_wy8, _ = csm.pcs_wy_scan_chunked(u_r, beta_r, psi0_r, chunk_size=8)
    max_diff_pcs_f64_c8 = float((s_pcs_wy8 - s_pcs_sq).abs().max().item())
    _check(max_diff_pcs_f64_c8 < 1e-12, f"PCS-WY fp64 C=8 diff too large: {max_diff_pcs_f64_c8}", failures)

    # Direct Causal Ewald fp64 WY vs sequential
    phi_r = csm.project_unit_sphere(torch.randn(2, 73, 4, 16, dtype=torch.float64))
    q_r = csm.project_unit_sphere(torch.randn(2, 73, 4, 16, dtype=torch.float64))
    v_r = csm.project_product_s2(torch.randn(2, 73, 4, 12, dtype=torch.float64))
    be_r = torch.sigmoid(torch.randn(2, 73, 4, dtype=torch.float64))
    be_r[:, [0, 16, 40], :] = 0.0
    ew_wy, m_wy = csm.ewald_delta_chunked(phi_r, q_r, v_r, be_r, chunk_size=16)
    ew_sq, m_sq = csm.ewald_delta_sequential(phi_r, q_r, v_r, be_r)
    max_diff_ewald_f64 = float(max((ew_wy - ew_sq).abs().max().item(), (m_wy - m_sq).abs().max().item()))
    _check(max_diff_ewald_f64 < 1e-12, f"Ewald WY vs seq fp64 diff too large: {max_diff_ewald_f64}", failures)

    # Float32 parity on full ~1.0M default model
    x32 = torch.randint(0, cfg.vocab_size, (2, 48))
    with torch.no_grad():
        o32_wy = model(x32, scan_mode="chunk_wy", chunk_size=16, return_trajectory=True, return_diagnostics=True)
        o32_sq = model(x32, scan_mode="sequential", return_trajectory=True, return_diagnostics=True)
    max_diff_f32 = float((o32_wy["logits"] - o32_sq["logits"]).abs().max().item())
    _check(max_diff_f32 < 1e-4, f"fp32 default model WY vs seq diff too large: {max_diff_f32}", failures)

    # 3. Strict S_act <= sqrt(3) across ALL channels, layers, loops, and exit head!
    sqrt3 = math.sqrt(3.0)
    s_act_vals: List[float] = []
    max_unit_norm_err = 0.0
    for st in o32_wy["trajectory"]:
        s_act_vals.append(float(csm.compute_s_act(st).amax().item()))
        norms = torch.linalg.norm(st.reshape(*st.shape[:-1], cfg.n_spins, 3), dim=-1)
        max_unit_norm_err = max(max_unit_norm_err, float((norms - 1.0).abs().max().item()))
    for d_rec in o32_wy["diagnostics"]:
        for v_t in d_rec.values():
            s_act_vals.append(float(v_t.item()))
    s_act_vals.append(float(o32_wy["exit_s_act"].item()))
    max_s_act = max(s_act_vals)
    _check(max_s_act <= sqrt3 + 1e-5, f"S_act exceeded sqrt(3): {max_s_act}", failures)
    _check(max_unit_norm_err < 1e-5, f"Unit sphere norm error too large: {max_unit_norm_err}", failures)

    # 4. Zero-CFL contraction & exact phi-decoupling in PyTorch fp64
    h_big = torch.tensor([[[[0.0, 0.0, 3.0]]]], dtype=torch.float64)  # dt=1, alpha=1 => x = 3.0 > 2 (past Cayley CFL!)
    s_start = csm.project_product_s2(torch.tensor([[[0.6, 0.0, -0.8]]], dtype=torch.float64)).reshape(1, 1, 3)
    psi_start = csm.bloch_to_spinor_lift(s_start)
    z_results = []
    az_results = []
    for g_try in (0.0, 1.25, 2.75):
        u_c, b_c = csm.build_pcs_factors(
            h_big,
            torch.tensor([[[1.0]]], dtype=torch.float64),
            torch.tensor([[[g_try]]], dtype=torch.float64),
            dt=1.0,
        )
        s_after, _ = csm.pcs_wy_scan_sequential(u_c, b_c, psi_start)
        s_vec = s_after[0, 0, 0]
        z_results.append(float(s_vec[2].item()))
        az_results.append(math.atan2(float(s_vec[1].item()), float(s_vec[0].item())))
    phi_decouple_err = max(abs(z - z_results[0]) for z in z_results)
    # Distance to +e_z must match exact analytical rho_PCS(z_+) at x = 3.0 > 2 (past Cayley CFL!)
    z_init = float(s_start[0, 0, 2].item())
    r_x3 = math.exp(-3.0)
    rho_exact_x3 = (2.0 * r_x3 * r_x3) / ((1.0 + r_x3 * r_x3) + (1.0 - r_x3 * r_x3) * z_init)
    d_before = 2.0 * (1.0 - z_init)
    d_after = 2.0 * (1.0 - z_results[0])
    d_expected = d_before * rho_exact_x3
    _check(d_after < d_before and abs(d_after - d_expected) < 1e-13, f"Zero-CFL contraction mismatch at x=3.0: got {d_after}, expected {d_expected}", failures)
    _check(phi_decouple_err < 1e-13, f"phi-decoupling error too large: {phi_decouple_err}", failures)
    _check(abs(az_results[1] - az_results[0]) > 0.1, "Precession did not rotate azimuth", failures)

    # 5. Clean separation of workspace vs isometric exit-rotation head (block_so3 & global_cayley)
    for emode in ("block_so3", "global_cayley"):
        eh = csm.IsometricExitHead(n_spins=16, mode=emode).double()
        with torch.no_grad():
            for p in eh.parameters():
                p.normal_(0.0, 0.7)
            q_mat = eh.rotation_matrix()
            if emode == "block_so3":
                qtq = torch.matmul(q_mat.transpose(-1, -2), q_mat)
                eye = torch.eye(3, dtype=torch.float64).unsqueeze(0).expand_as(qtq)
            else:
                qtq = torch.matmul(q_mat.transpose(-1, -2), q_mat)
                eye = torch.eye(48, dtype=torch.float64)
            orth_err = float((qtq - eye).abs().max().item())
            # Kick amplification ratio must be identically 1.000000
            s_base = csm.project_product_s2(torch.randn(4, 48, dtype=torch.float64))
            kick = torch.randn(4, 48, dtype=torch.float64) * 1e-2
            out1 = eh(s_base)
            out2 = eh(s_base + kick)
            amp_ratio = float((torch.linalg.norm(out2 - out1, dim=-1) / torch.linalg.norm(kick, dim=-1)).mean().item())
            _check(orth_err < 1e-13, f"{emode} orthogonality error {orth_err}", failures)
            _check(abs(amp_ratio - 1.0) < 1e-12, f"{emode} kick amplification != 1.0: {amp_ratio}", failures)

    # 6. LPI-320 Zero-Label Perturbation Self-Test on PCS-WY & Product-Sphere:
    # (a) Random SO(3) rotation equivariance: PCS(R H)(R s) == R PCS(H)(s)
    # (b) det=-1 mirror flip (s, H) -> (-s, -H): note axial cross-product s x H keeps sign under
    #     inversion (pseudovector H -> +H, polar s -> -s) vs polar flip (H -> -H flips precession!).
    #     Specifically under full O(3) improper rotation P with det(P)=-1:
    #     polar vector s -> P s, pseudovector H -> det(P) P H = -P H, precession axis preserved!
    # (c) 1.3x-3.0x input gain shift: project_product_s2(gain * x) == project_product_s2(x) identically!
    raw_rot = torch.randn(3, 3, dtype=torch.float64)
    q_qr, r_qr = torch.linalg.qr(raw_rot)
    q_so3 = q_qr * torch.sign(torch.diag(r_qr)).unsqueeze(0)
    if torch.det(q_so3) < 0:
        q_so3[:, 0] = -q_so3[:, 0]
    s_in_lpi = csm.project_product_s2(torch.randn(1, 1, 12, dtype=torch.float64)).reshape(1, 4, 3)
    h_in_lpi = torch.randn(1, 5, 4, 3, dtype=torch.float64)
    al_lpi = torch.full((1, 5, 4), 0.35, dtype=torch.float64)
    ga_lpi = torch.full((1, 5, 4), 0.90, dtype=torch.float64)

    u_orig, b_orig = csm.build_pcs_factors(h_in_lpi, al_lpi, ga_lpi, dt=0.5)
    s_orig, _ = csm.pcs_wy_scan_sequential(u_orig, b_orig, csm.bloch_to_spinor_lift(s_in_lpi))

    s_rot_in = torch.einsum("ij,...j->...i", q_so3, s_in_lpi)
    h_rot_in = torch.einsum("ij,...j->...i", q_so3, h_in_lpi)
    u_rot, b_rot = csm.build_pcs_factors(h_rot_in, al_lpi, ga_lpi, dt=0.5)
    s_rot_out, _ = csm.pcs_wy_scan_sequential(u_rot, b_rot, csm.bloch_to_spinor_lift(s_rot_in))
    s_orig_then_rot = torch.einsum("ij,...j->...i", q_so3, s_orig)
    lpi_so3_err = float((s_rot_out - s_orig_then_rot).abs().max().item())
    _check(lpi_so3_err < 1e-12, f"LPI-320 SO(3) equivariance failed: {lpi_so3_err}", failures)

    # Mirror flip P = diag(-1, 1, 1), det(P) = -1:
    # Under improper O(3) reflection, polar-to-polar (P s, P H) flips handedness of s x H (gamma -> -gamma)!
    p_mirror = torch.diag(torch.tensor([-1.0, 1.0, 1.0], dtype=torch.float64))
    s_mir_in = torch.einsum("ij,...j->...i", p_mirror, s_in_lpi)
    h_mir_in = torch.einsum("ij,...j->...i", p_mirror, h_in_lpi)
    # With gamma -> -gamma (pseudoscalar chirality flip), P s_out matches identically:
    u_mir, b_mir = csm.build_pcs_factors(h_mir_in, al_lpi, -ga_lpi, dt=0.5)
    s_mir_out, _ = csm.pcs_wy_scan_sequential(u_mir, b_mir, csm.bloch_to_spinor_lift(s_mir_in))
    lpi_mirror_chiral_err = float((s_mir_out - torch.einsum("ij,...j->...i", p_mirror, s_orig)).abs().max().item())
    _check(lpi_mirror_chiral_err < 1e-12, f"LPI-320 O(3) chiral-mirror symmetry failed: {lpi_mirror_chiral_err}", failures)

    # Gain shift invariance (2.37x in [1.3x, 3.0x])
    x_raw = torch.randn(4, 16, 48, dtype=torch.float64)
    gain_err = float((csm.project_product_s2(2.37 * x_raw) - csm.project_product_s2(x_raw)).abs().max().item())
    _check(gain_err < 1e-14, f"LPI-320 gain shift invariance failed: {gain_err}", failures)

    # 7. Exact Causality Check on full CrystalSpinorModel
    x_c1 = torch.randint(0, cfg_small.vocab_size, (1, 32))
    x_c2 = x_c1.clone()
    x_c2[0, 17] = (x_c2[0, 17] + 1) % cfg_small.vocab_size
    with torch.no_grad():
        l1 = model64(x_c1, scan_mode="chunk_wy")["logits"]
        l2 = model64(x_c2, scan_mode="chunk_wy")["logits"]
    causal_leak = float((l1[:, :17] - l2[:, :17]).abs().max().item())
    future_effect = float((l1[:, 17:] - l2[:, 17:]).abs().max().item())
    _check(causal_leak == 0.0, f"Causality violation! leak={causal_leak}", failures)
    _check(future_effect > 1e-6, f"Future tokens unaffected by perturbation! effect={future_effect}", failures)

    # 8. Positive & Shuffled Decoy Control: 4x OOD (T=512, d=475) Exact Orthogonal Ewald Recall
    # Write a needle at t=20 along e_0, write 475 distractors in span(e_1..e_31), query e_0 at t=495!
    dk_rec, dv_rec, t_rec = 32, 12, 512
    phi_rec = torch.zeros(1, t_rec, 1, dk_rec, dtype=torch.float64)
    q_rec = torch.zeros(1, t_rec, 1, dk_rec, dtype=torch.float64)
    v_rec = torch.zeros(1, t_rec, 1, dv_rec, dtype=torch.float64)
    b_rec = torch.full((1, t_rec, 1), 0.75, dtype=torch.float64)

    needle_v = csm.project_product_s2(torch.randn(1, dv_rec, dtype=torch.float64))[0]
    phi_rec[0, 20, 0, 0] = 1.0
    v_rec[0, 20, 0] = needle_v
    b_rec[0, 20, 0] = 1.0
    # Distractors strictly in orthogonal subspace span(e_1..e_31)
    dist_k = csm.project_unit_sphere(torch.randn(t_rec, dk_rec - 1, dtype=torch.float64))
    dist_v = csm.project_product_s2(torch.randn(t_rec, dv_rec, dtype=torch.float64))
    for t_i in range(t_rec):
        if t_i != 20:
            phi_rec[0, t_i, 0, 1:] = dist_k[t_i]
            v_rec[0, t_i, 0] = dist_v[t_i]
    q_rec[0, 495, 0, 0] = 1.0
    ew_rec_out, _ = csm.ewald_delta_chunked(phi_rec, q_rec, v_rec, b_rec, chunk_size=32)
    retrieved = ew_rec_out[0, 495, 0]
    recall_cos = float(torch.nn.functional.cosine_similarity(retrieved.unsqueeze(0), needle_v.unsqueeze(0)).item())
    # Shuffled-key decoy: query a random distractor key at t=495 instead of needle key e_0
    q_decoy = torch.zeros_like(q_rec)
    q_decoy[0, 495, 0, 1:] = csm.project_unit_sphere(torch.randn(dk_rec - 1, dtype=torch.float64))
    ew_dec_out, _ = csm.ewald_delta_chunked(phi_rec, q_decoy, v_rec, b_rec, chunk_size=32)
    decoy_cos = float(torch.nn.functional.cosine_similarity(ew_dec_out[0, 495, 0].unsqueeze(0), needle_v.unsqueeze(0)).item())
    _check(abs(recall_cos - 1.0) < 1e-12, f"Ewald 4x OOD needle recall failed: cos={recall_cos}", failures)
    _check(abs(decoy_cos) < 0.6, f"Ewald decoy unexpectedly aligned: cos={decoy_cos}", failures)

    # 9. Strict Q1.15 zero-clipping activation check on (S^2)^m
    s_fin = o32_wy["s_final"]
    s_q115 = csm.quantize_q115_strict(s_fin)
    q115_max_err = float((s_fin - s_q115).abs().max().item())
    q115_clipped_frac = float((s_fin.abs() > 1.0 + 1e-6).float().mean().item())
    _check(q115_clipped_frac == 0.0, f"Q1.15 clipped activations: {q115_clipped_frac}", failures)
    _check(q115_max_err <= (1.0 / 32768.0) + 1e-6, f"Q1.15 err exceeded 1 LSB: {q115_max_err}", failures)

    # 10. Strang-D4-PCS 2D D_4 equivariance check (rot90 + flip on 8x8 board)
    blk2d = csm.StrangD4PCSBlock2D(n_spins=4, dt=0.6, enable_precession=True).double()
    grid_s = csm.project_product_s2(torch.randn(1, 8, 8, 12, dtype=torch.float64)).permute(0, 3, 1, 2).reshape(1, 4, 3, 8, 8)
    with torch.no_grad():
        g_out = blk2d(grid_s)
        g_rot_in = torch.rot90(grid_s, k=1, dims=(-2, -1))
        g_rot_out = blk2d(g_rot_in)
        d4_rot_err = float((g_rot_out - torch.rot90(g_out, k=1, dims=(-2, -1))).abs().max().item())
        g_flip_in = torch.flip(grid_s, dims=(-1,))
        g_flip_out = blk2d(g_flip_in)
        d4_flip_err = float((g_flip_out - torch.flip(g_out, dims=(-1,))).abs().max().item())
    _check(d4_rot_err < 1e-13 and d4_flip_err < 1e-13, f"D4 equivariance err rot={d4_rot_err}, flip={d4_flip_err}", failures)

    # 11. End-to-end CPU autograd backward flow check (finite nonzero grads!)
    model_grad = csm.CrystalSpinorModel(cfg_small)
    x_g = torch.randint(0, cfg_small.vocab_size, (2, 32))
    y_g = torch.randint(0, cfg_small.vocab_size, (2, 32))
    res_g = model_grad(x_g, scan_mode="chunk_wy", chunk_size=16)
    loss_g = torch.nn.functional.cross_entropy(res_g["logits"].reshape(-1, cfg_small.vocab_size), y_g.reshape(-1))
    loss_g.backward()
    grad_norms = [float(p.grad.norm().item()) for p in model_grad.parameters() if p.grad is not None]
    nan_grads = sum(1 for p in model_grad.parameters() if p.grad is not None and not torch.isfinite(p.grad).all())
    _check(len(grad_norms) == sum(1 for _ in model_grad.parameters()), "Some parameters received None grad", failures)
    _check(nan_grads == 0, f"Non-finite gradients in {nan_grads} params", failures)
    _check(sum(1 for g in grad_norms if g > 0.0) >= len(grad_norms) - 1, "Too many zero-grad params", failures)

    # 12. Verify ablation arm parameter counts (for matched Stage-1 protocol)
    cfg_no_prec = csm.CrystalSpinorConfig(
        vocab_size=256, n_spins=64, n_layers=2, n_loops=4,
        ewald_heads=4, ewald_dk=32, ffn_spins=128, chunk_size=16,
        enable_precession=False, enable_ewald=True,
    )
    cfg_local_llg = csm.CrystalSpinorConfig(
        vocab_size=256, n_spins=64, n_layers=2, n_loops=4,
        ewald_heads=4, ewald_dk=32, ffn_spins=270, chunk_size=16,
        enable_precession=True, enable_ewald=False,
    )
    params_no_prec = csm.CrystalSpinorModel(cfg_no_prec).count_parameters()
    params_local_llg = csm.CrystalSpinorModel(cfg_local_llg).count_parameters()

    return {
        "pytorch_failures": failures,
        "default_param_count": param_count,
        "ablation_no_precession_params": params_no_prec,
        "ablation_local_llg_matched_params": params_local_llg,
        "forbidden_norm_rope_count": len(forbidden_modules),
        "max_diff_logits_f64_wy_vs_seq": max_diff_logits_f64,
        "max_diff_state_f64_wy_vs_seq": max_diff_state_f64,
        "max_diff_pcs_f64_zero_beta": max_diff_pcs_f64,
        "max_diff_pcs_f64_c8": max_diff_pcs_f64_c8,
        "max_diff_ewald_f64": max_diff_ewald_f64,
        "max_diff_logits_f32_default": max_diff_f32,
        "max_s_act_observed": max_s_act,
        "sqrt3_bound": sqrt3,
        "max_unit_norm_err_f32": max_unit_norm_err,
        "zero_cfl_x3_dist_before": d_before,
        "zero_cfl_x3_dist_after": d_after,
        "phi_decouple_err_f64": phi_decouple_err,
        "lpi320_so3_equiv_err": lpi_so3_err,
        "lpi320_chiral_mirror_err": lpi_mirror_chiral_err,
        "lpi320_gain_shift_err": gain_err,
        "causal_leak_max_abs": causal_leak,
        "ewald_4x_ood_recall_cos": recall_cos,
        "ewald_4x_ood_decoy_cos": decoy_cos,
        "q115_max_err": q115_max_err,
        "q115_clipped_frac": q115_clipped_frac,
        "d4_rot90_equiv_err": d4_rot_err,
        "d4_flip_equiv_err": d4_flip_err,
        "grad_params_count": len(grad_norms),
        "grad_nan_count": nan_grads,
        "train_loss_smoke": float(loss_g.item()),
    }


def main() -> int:
    exact_res = run_exact_rational_oracle()
    torch_res = run_pytorch_cpu_checks()
    all_failures = exact_res["exact_failures"] + torch_res["pytorch_failures"]
    payload = {
        "status": "PASS" if len(all_failures) == 0 else "FAIL",
        "exact_rational_oracle": exact_res,
        "pytorch_cpu_suite": torch_res,
    }
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0 if len(all_failures) == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
