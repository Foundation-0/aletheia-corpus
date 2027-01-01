# Offline Upstream Bug Report Notes (NVIDIA Organizations)

**STATUS: AWAITING_PI_SIGN_OFF (OFFLINE RECORD ONLY; ZERO EXTERNAL GITHUB POSTS OR CALLS).**

Each section below prepares one standalone issue note targeting a pinned commit. Each states the observed code path, exact reproduction, mathematical behavior, and a neutral question for maintainers.

---

## Report 1: `nvidia-nemo/Emerging-Optimizers` (`298c02b5d7c0`)

**Proposed Title:** `Muon(coefficient_type="aol")` with default `num_ns_steps=8` negates full-rank updates (`I_4 -> -I_4`)

### Observed behavior

In `emerging_optimizers/orthogonalized_optimizers/muon.py:92-93`, `Muon` defaults to `num_ns_steps: int = 8`. In `muon_utils.py:72-76`, the `"aol"` schedule has four tuples starting with `(4.0098, -7.0585, 2.4635)`.

In `muon_utils.py:96-100`, `_COEFFICIENT_ITER_MODES` omits `"aol"`, so `get_coefficient_iterator` defaults to `mode="cycle"`. Line 225 applies Frobenius normalization before the polynomial steps.

At step 0, `p_0(s) = s * (4.0098 - 7.0585 * s^2 + 2.4635 * s^4)` crosses zero at `s_crit in (0.8836, 0.8837)` and gives `p_0(1) = -0.5852 < 0`.

At `num_ns_steps=4`, any matrix with top normalized singular value `s_1 > 0.8837` flips sign on its dominant singular direction. For `G = diag(12, 5)` (`||G||_F = 13`, `s_1 = 12/13`), `<G / ||G||_F, NS_aol_4(G)> < -0.55`.

At the default `num_ns_steps=8`, every typical singular value in `[0.05, 0.80]` converges to `y_4 > 0.98 > s_crit` after step 4. Step 5 restarts at `p_0`, flipping the entire spectrum negative, and steps 6 through 8 land at `y_8 < -0.98`.

On the 4x4 identity matrix `G = I_4` (all normalized singular values equal `1/2`), `newton_schulz(I_4, steps=8, coefficient_type="aol")` returns approximately `-1.0017 * I_4`.

### Minimal reproduction

```python
import torch
from emerging_optimizers.orthogonalized_optimizers.muon_utils import newton_schulz

eye4 = torch.eye(4, dtype=torch.float32)
out8 = newton_schulz(eye4, steps=8, coefficient_type="aol")
print("diag(NS_aol_8(I_4)):", torch.diag(out8))

g = torch.diag(torch.tensor([12.0, 5.0], dtype=torch.float32))
out4 = newton_schulz(g, steps=4, coefficient_type="aol")
print("<G/||G||_F, NS_aol_4(G)>:", (g / g.norm() * out4).sum().item())
```

### Question for maintainers

Is `"aol"` intended to be restricted to `steps == 4` (like `"cubic5"` at `muon_utils.py:243`) and paired with spectral rescaling below `0.88`, or should `_COEFFICIENT_ITER_MODES` map `"aol"` to `"repeat_last"` so default `Muon(coefficient_type="aol")` does not restart at `p_0`?

---

## Report 2: `nvidia-bionemo/avgflow` (`5cca12f6bcc2`)

**Proposed Title:** `minimal_avg_flow.py` uniform trapezoid breaks `conv(SO(3))` at `F = diag(c, c, -c)`, and `flow_matcher.py` reuses unsplit `rng`

### Observed behavior

**Quadrature violation of `conv(SO(3))` chirality (`avgflow/flow_matcher/minimal_avg_flow.py:252-270`).** For any matrix in the convex hull of `SO(3)`, the diagonal obeys `g_1 + g_2 - g_3 <= 1` (from quaternion identity `R_11 + R_22 - R_33 = 1 - 4 q_3^2 <= 1`).

At `F = diag(c, c, -c)`, the exact Matrix-Fisher expectation is `g_1 = g_2 = -g_3 = 1/3 - I_1(2c) / (3 c (I_0(2c) + I_1(2c))) < 1/3`, so `g_1 + g_2 - g_3 < 1` for every `c > 0`.

Because `a = 2 * (s_3 + s_1) = 0 <= 1.0`, `factor()` picks the 512-point uniform trapezoid `r2` on `[0, 1]`. The integrand `e^{-2cx} I_0(2cx)` decays as `(4 pi c x)^{-1/2}`, while the trapezoid assigns a constant weight `1/1022` to `x = 0` (`f(0) = 1`).

Exact rational interval bounds on `minimal_avg_flow.py`'s `bessel0` and `r2` give:

| `c` | `r2` (512-pt) `g_1 + g_2 - g_3` | Inside `conv(SO(3))` (`<= 1`)? | `x = u^2` (64-pt) `g_1 + g_2 - g_3` |
| ---: | :---: | :---: | :---: |
| `5,000` | `>= 1.166` | No | `<= 0.986` |
| `50,000` | `>= 1.524` | No | `<= 0.984` |
| `500,000` | `>= 2.088` | No | `<= 0.983` |
| `5,000,000` | `>= 2.587` | No | `<= 0.983` |

As `c` grows (routine at `t in [0.95, 0.999]` in `flow_matcher.py:148`), the output approaches `diag(1, 1, -1)` in `O^-(3)` (`det = -1`), a mirror reflection outside `conv(SO(3))`. Substituting `x = u^2` (`dx = 2 u du`) removes the `x^{-1/2}` singularity at `u = 0` and keeps even a 64-point rule inside `conv(SO(3))`.

**Unsplit JAX PRNG key reuse (`avgflow/flow_matcher/flow_matcher.py:143-159`).** Line 143 splits `rng` once into `(rng, sc_rng, t_rng)`, then passes the same `rng` key to `jax.random.uniform(rng)` (L148), `jax.random.beta(rng)` (L150), and `jax.random.normal(rng)` (L159), correlating flow time `t` with initial noise `x_0`.

### Question for maintainers

Is the `a <= 1.0` quadrature path expected to remain inside `conv(SO(3))` for large reflected concentrations `c >= 5,000`, and was the shared `rng` across `t`, `t_beta`, and `x0` in `flow_matcher.py:148-159` unintentional?

---

## Report 3: `NVlabs/GatedDeltaNet-2` (`de8476de0fec`)

**Proposed Title:** `_gdn2_beta_guard_fwd_kernel` false-alarm contrast collapse under heterogeneous decay and out-of-band clamp bypass

### Observed behavior

In `lit_gpt/gdn2_ops/chunk_gdn2.py:181-208`, `_gdn2_beta_guard_fwd_kernel` guards single-step contractivity of `A = (I - k (b * k)^T) Diag(alpha)` via `g_max = tl.max(b_g, axis=1)` (L181), `c2 = tl.exp(-2.0 * g_max)` (L193), `r2_crit = tl.maximum((c2 - 1) * (1 - (1 - a)^2 / c2), 0.0)` (L194-197), and `unsafe = m_r & has_key & (r2 > r2_crit)` (L200).

**False-alarm collapse on inactive slow-memory channels.** Taking `g_max` across all channels includes channels with `k_j = 0`. On `k = (3/5, 4/5, 0)`, `b = (0, 1, 0)`, `alpha = (1/2, 1/2, 9999/10000)`, `A` is strictly contractive (Sylvester-Schur slack `6681/5625 > 0`), yet `g_max` picks channel 2 (`alpha_2 = 0.9999`), giving `r2 / r2_crit > 1000` and `eta^2 < 10^{-3}` (over 96.8% contrast reduction).

**Out-of-band bypass when `|1 - a| > c`.** Clamping `r2_crit` at `0.0` leaves `r2 > r2_crit` false when `r2 == 0` and `a > 1 + c`. On `k = (1, 1)`, `b = (2, 2)`, `alpha = (4/5, 4/5)`, `a = 4 > 1 + 5/4`, `r2 = 0`, `r2_crit` clamps to `0`, and `unsafe` is `False`, letting an exploding update (`||A||_2 = 12/5 = 2.4`) pass unchanged.

### Exact heterogeneous criterion

For arbitrary `k`, `b`, and `alpha in [0, 1)^d`, `||A||_2 <= 1` holds if and only if
`(sum k_i^2 / (1 - alpha_i^2)) * (sum alpha_i^2 b_i^2 k_i^2 / (1 - alpha_i^2)) <= (1 + sum alpha_i^2 b_i k_i^2 / (1 - alpha_i^2))^2`.
This reduces identically to line 194 under uniform decay and needs one `O(d_k)` reduction per row.

### Question for maintainers

Is `_gdn2_beta_guard_fwd_kernel` expected to guard only unit-normalized keys with `a <= 1 + c`, or would a decay-weighted reduction and an explicit `r2_crit_raw < 0` check match the intended contractivity guarantee?

---

## Report 4: `NVIDIA/Model-Optimizer` (`354a73ab65dd`)

**Proposed Title:** `mxfp4_to_nvfp4_global_amax` hardcodes `E4M3_MAX = 448`, making all 18 octaves inexact when `four_over_six` uses `256`

### Observed behavior

In `modelopt/torch/quantization/utils/numeric_utils.py:62`, `mxfp4_to_nvfp4_global_amax` computes `global_amax = 6 * 448 * 2^(k_max - 8)` so that `scale_2 = 2^m` is an exact power of 2 when normalized by `E4M3_MAX = 448.0`. However, `numeric_utils.py:182` and `qtensor/nvfp4_tensor.py:36-46` normalize by `fp8_max_for_normalization = 256.0` when `four_over_six` is enabled.

Combining `global_amax = 6 * 448 * 2^m` with denominator `6 * 256` gives `scale_2 = (7/4) * 2^m` and per-block scale `(4/7) * 2^(k_j - m)`. Because `7` does not divide any power of 2, `(4/7) * 2^d` is not representable in `E4M3FN` for any octave `d`, breaking lossless casting on every block.

### Question for maintainers

Should `mxfp4_to_nvfp4_global_amax` accept `fp8_max_for_normalization` (using `256` under `four_over_six`) so `scale_2` remains an exact power of 2 in both modes?

---

## Report 5: `NVlabs/FastGen` (`21ac80c78c6c`)

**Proposed Title:** High-noise corner silently zeroes finite-difference JVP (`factor = 0`) in `MeanFlowModel`, and `rebalance_to_flow_matching` creates bistable minima

### Observed behavior

**Silent corner JVP zeroing (`fastgen/methods/trajectory_matching/mean_flow.py:271-276`, `common_loss.py:362-371`).** In `_estimate_jvp_finite_difference`, `is_fwd_step_valid = (t + eps <= max_t)` and `is_bwd_step_valid = (t - eps >= min_t) & (t - eps > r)`.

On the strip `0 < t - r <= eps`, accuracy drops from central `O(eps^2)` to one-sided `O(eps)` (a 151x error increase on `u(t) = t^3` at `t = 0.5, eps = 0.01`).

On the high-noise corner `t > max_t - eps` and `t - r <= eps` (such as `t = 0.995, r = 0.990, eps = 0.01, max_t = 1.0`), both flags are `False`, `span == 0`, and `common_loss.py:371` sets `factor = 0.0`, silently zeroing the JVP.

**Adaptive-weight bistability on stochastic velocity targets (`mean_flow.py:414, 479`).** Under `poly_1.0` or `rebalance_to_flow_matching` (`1 / (loss + 1e-5)`), the stationary condition on a stochastic bimodal velocity `v_t in {0, 1}` with posterior `(2/5, 3/5)` is a redescending Lorentzian cubic.

Its value at the true continuity-equation expectation is `F(3/5) = -6/125 != 0`, and it has two stable local minima within `10^{-3}` of both `0` and `1` instead of a unique minimum at `E[v_t | x_t] = 3/5`.

### Question for maintainers

Is silent zeroing of the JVP on the corner `t > max_t - eps, t - r <= eps` intentional, or should sampling clip `(t, r)` away from that corner when `use_jvp_finite_diff` is enabled?
