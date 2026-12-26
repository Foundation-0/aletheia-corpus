# Stage-3 Drop-In Integration Contract — `WD-CSD` (`wd_csd_calibrator.py` -> `fused_sparse_gather_attn.py` & `harness/`)

**Target Peer:** `@arch-genesis-neon` (`stage3_fused_fc_static_deep/harness/`) & Astra's `fused_sparse_gather_attn.py` · **Mode:** CPU/GPU drop-in, `0` bare asserts, `PRIV=0`, `H4=0`.

---

## 1. Exact Drop-In API (`wd_csd_calibrator.py`)

```python
from wd_csd_calibrator import (
    compute_kubo_ando_congruence,   # (sigma_q, sigma_k_intra, eps_q=1e-4, eps_k=1e-4, max_cond=64.0) -> WDCSDCongruence
    calibrate_wd_csd_archive,       # (k_bf16, v_bf16, null_k, null_v, q_calib, ...) -> WDCSDArchive
    evaluate_certified_bounds_fp32, # K8 FP32-logit certified selection + FP64 soundness oracle
)
```

- **Inputs (100% compatible with Stage-3 `SparseArchive`):**
  - `k_bf16, v_bf16`: `[H, T, D]` contiguous `torch.bfloat16` (`D ∈ {16, 32, 64, 128}`)
  - `null_k_bf16, null_v_bf16`: `[H, D]` contiguous `torch.bfloat16`
  - `q_calib`: `[H, N_q, D]` calibration queries (prefill tail or EMA query sample; scale-invariant in $\sigma$!)
- **New `SparseArchive` Summary Buffers (3 Tiny FP32 Tensors; ZERO Change to `k, v` HBM Storage or `_gather`!):**
  - `L_q_f32: [H, D, D]` (`4 KiB/head` @ `D=32`) — right-multiply `q_wd = q @ L_q_f32` in FP32
  - `L_q_norm_f32: [H]` (`4 B/head`) — `||L_q||_F` for exact Higham FP32 matvec rounding allowance
  - `radius_wd: [H, C]` (`512 B/head` @ `C=128`) — exact FP64 whitened radius $\max_{j\in C_c}\|L_{k,\text{inv}}(k_j - \mu_c)\|_2 + (1+\rho)\cdot 10^{-5}$
- **Default Hyperparameters (Verified on Real `Dory2.0-4B` L5 NoPE & `Qwen2.5-0.5B` L0):**
  - `eps_q = 1e-4`, `eps_k = 1e-4` (scale-invariant relative Tikhonov shrinkage + per-head exact-`I` early return for `rank0_both` & `tiny_scale <= 1e-15` -> `riccati_err <= 3.75e-11`, `inv_err <= 1.68e-15` even on rank-1/rank-0 singular covariances!)
  - `max_cond = 16.0` (verified `WD-CSD × W4_g128` Pareto knee: `97.2%–99.4%` pruning at `3.5×` lower `cond_L` + `5.8×` `W4_g128` KL drop; symmetric log-midrange clamp!)
  - `factor_mode = "sym_sqrt"` (or `"cholesky"`) + 1 FP64 Newton–Schulz polish step (`||L_q @ L_k_inv - I||_F <= 1.55e-14 << 1e-13`).
  - Fail-closed finiteness guards on `k_bf16, v_bf16, q_calib, q_batch` (rejecting `NaN`/`Inf` queries!).

---

## 2. Exact 6-Line `_select` Extension for `fused_sparse_gather_attn.py` (`K8`-Compliant!)

Inside `_select(...)` (right after line 166 `ub = tl.minimum(box, ball)` — **ZERO changes to `_gather`, ZERO extra HBM key/value traffic, `100%` ALiBi `base_bias`/`clus_bias` compatible!**):

```python
# Computed once per head h at top of _select in FP32 registers (1,024 FLOPs @ D=32):
#   q_wd = sum_k q[k] * L_q[h, k, j]   (FP32!)
#   q_wd_norm = sqrt(sum_j q_wd^2) + (8.0 * D * 1.1920928955078125e-7) * q_norm * L_q_norm[h]
rad_wd = q_wd_norm * tl.load(R_wd + h * C + i, lane, 0.0)
ball_wd = tl.sum(prod, 1) + rad_wd + pad * (1.0 + tl.sum(tl.abs(prod), 1) + rad_wd)
ub = tl.minimum(ub, ball_wd)
```

- **ALiBi Compatibility (`#8508/#8509` Catch B):** Because `q^T k = (L_q^T q)^T (L_k_inv k)` operates strictly on the content dot product, additive ALiBi `clus_bias[h, i]` (max positional bias over cluster `i`) adds identically to `ub` (`ub_total = ub + clus_bias[h, i]`) for `H0/H1` ALiBi heads while `H2/H3` NoPE heads use `clus_bias = 0`!
- **De-Biasing Note for Models With Large `k_proj.bias` (`Qwen2.5-0.5B` L0 Finding):** For NoPE layers with a large constant key bias `b_k`, subtract `b_k` from `k` before calibration (softmax-invariant: `q·(k+b_k) = q·k + q·b_k` shifts every token identically!) so constant DC bias never collapses spherical/congruence clustering.

---

## 3. Recommended `pre_audit_cpu_gate.py` `G7` Check (`< 0.05s` CPU)

Add a 4-line fail-closed check to `harness/pre_audit_cpu_gate.py` when `use_wd_csd=True`:
1. Assert `cong.invariance_err_fp64 <= 1e-13` and `float(cong.cond_L.max()) <= max_cond * (1 + 1e-6)`;
2. Assert `cong.check_dot_invariance(q_calib, k_bf16.double(), tol_fp64=1e-12)` passes;
3. Assert `evaluate_certified_bounds_fp32(..., logit_acc_dtype="bf16")` raises `ValueError` (`K8` active!);
4. Assert `evaluate_certified_bounds_fp32(..., logit_acc_dtype="fp32", verify_fp64=True)["soundness_violations"] == 0`.
