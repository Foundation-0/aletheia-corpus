# Locally Staged Portable `goombalab/ark` Patch (`0-bpw` `k_bias` Log-Mass Gauge Shift & RoPE Linear-Branch Guard)

> **LOCAL STAGING ONLY — DO NOT PUSH OR OPEN A 3RD-PARTY PR WITHOUT EXPLICIT PI SIGN-OFF.**

- **Target Upstream Repo:** `goombalab/ark` (License: `MIT`)
- **Pinned Base Commit:** `7b07cdf12e7d63f57d88a6fdb3507283ae26d92c`
- **Patch File:** `0001-ark-kbias-logmass-gauge-and-rope-guard.patch`
- **Touched Upstream Files (100% backward-compatible optional kwargs):**
  1. `fla/ops/ark/materialize.py`: Adds `RoPELinearBranchObstructionError`, `_guard_linear_branch_rope(...)`, `compute_kbias_log_mass_gauge_shift(query, k_bias, scale=...)`, and optional `kbias_log_mass_shift` / `linear_branch_uses_rope` / `linear_dot_products` kwargs to `_blend_attention_weights(...)` (preserving `-inf` empty exponential rows).
  2. `fla/ops/ark/log_state_recurrence/chunk_o.py`: Adds optional `kbias_log_mass_shift` and `linear_branch_uses_rope` guard to `chunk_log_state_fwd_o(...)` (zero overhead when `None`/`False`).

## Mathematical Motivation

Constant key-bias separation `k_j = k_tilde_j + b_k` cancels inside pure softmax because `c = exp(s * q^T b_k) > 0` scales numerator and denominator identically. Inside Ark's hybrid exponential + positive-kernel linear blend, `c` does **not** cancel: omitting the scalar `0-bpw` log-mass gauge shift `log Z_exp += s * (q^T b_k)` corrupts the blended output by:

```text
o_true - o_shifted(gamma) =
    ((c - gamma) * Z_lin * Z_exp_tilde * (o_exp_tilde - o_lin))
    / ((Z_lin + c * Z_exp_tilde) * (Z_lin + gamma * Z_exp_tilde))
```

(exact witness: `5376/8023` when `c = 5/2, gamma = 1`, machine-checked in `Foundation-0/math0` `KeyBiasGauge.lean`).

Conversely, rotating linear-branch features with `SO(2)` RoPE can produce negative inner products (exact witness: `-394/125 < 0`), which break `log Z_lin` positivity and cannot be folded into a scalar log-mass shift. The patch enforces an explicit fail-closed `RoPELinearBranchObstructionError` guard rather than silently accepting signed linear-branch mass.

## Apply & Verification

```bash
git apply --check 0001-ark-kbias-logmass-gauge-and-rope-guard.patch
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_ark_kbias_patch.py
```
