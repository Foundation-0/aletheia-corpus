# Stage-3 Triton Kernel Pre-Silicon Red-Team (`#8509`, CPU-Only `TRITON_INTERPRET=1`)

**Audited:** `fused_householder_delta.py` (`397L`), `fused_sparse_gather_attn.py` (`459L`), `KERNEL_DESIGN_AND_PROOFS.md` (`190L`), `CUDA_VISIBLE_DEVICES=""`.

## 1. `fused_sparse_gather_attn.py` — 3 Pre-Silicon Bugs Found (Live `TRITON_INTERPRET=1` Repro)
1. **[P0] `(-inf) - (-inf) = NaN` Poison in `_padded_gather:277-278` & `_gather:208-209`:** When a split encounters a `BLOCK=32` tile where every score `a == -float("inf")` while running max `m == -float("inf")` (e.g., `-inf` padded `base_bias` of length `B=32` or a kept cluster with all `-inf` `clus_bias`), `next_m = -inf` triggers `tl.exp((-inf) - (-inf)) = NaN`, permanently poisoning `z, y` across `_merge` (`Test 1 & Test 3: out = [nan, nan, nan, nan]`, even though `_merge:230` explicitly guarded `top == -inf`!).
   - **Fix:** Guard `safe_m = tl.where(next_m == -float("inf"), 0.0, next_m)` in both `_gather` and `_padded_gather` (`scale = tl.exp(m - safe_m)`, `w = tl.exp(a - safe_m)`).
2. **[P1] Non-Contiguous `q_scaled` Rejects `_preselected` (`line 300`):** Unlike the packed branch (`line 345: q = q_scaled.contiguous()`), `_preselected` enforces `q.is_contiguous()` and throws `ValueError: incompatible preselected decode buffers` on sliced query views (`Test 2`). Fix: `q = q_scaled.contiguous()`.
3. **[P1] Missing Guardrails + Silent Fallback Seam:** `fused_sparse_gather_attn.py` lacks an `FLA_TILELANG=0` / `Triton >= 3.7.1` Hopper check, `_preselected` omits finite/`abs <= 2^20` checks, and (per `#8508/#8511`) `architecture_v3.py:1058,1062` silently blocks auto-loaded Triton dispatch on both `fc_static_deep_v3` and `NoPE`.

## 2. `fused_householder_delta.py` — Edge-Case Parity PASS + 2 `sm_86` Risks
1. **Verified Edge Cases (`TRITON_INTERPRET=1` vs FP64 oracle, `T=1, 33, 35`):**
   - Non-multiple-of-32 padding (`T=1, 33, 35`), `GQA (Hk=1, Hv=4)`, `dy=None` (`sn`-only VJP), strided `base_buf.unbind(2)` (`QS=KS=VS=192 != DQ=64`, FP32 `b=2.0`: `fwd=1.19e-6`, `grad=4.29e-6`), `beta=0.0` at `T=1` (`fwd=0.0`), and `g=-1000 -> -0.01` reset (`fwd=8.38e-7`, `grads <= 3.62e-5`) ALL PASS cleanly.
2. **[P1] `sm_86` Backward Occupancy Bottleneck (`255` regs/thread × `8` warps = `65,280` regs/CTA):** Zero register spills, yet `65,280` regs vs `sm_86`'s `65,536` regs/SM limits `_hd_backward` to **1 CTA/SM (`8/48` warps = `16.7%` max occupancy)**, risking memory-latency starvation under small `B * H`.
3. **[P2] Domain Assumptions:** Kernel relies strictly on caller enforcing `g <= 0` and `beta in (0, 2)` (`g = +0.5` diverges `cond(ut) = 2.16e14`; `C=32` FP32 IEEE `_mm` + `_inverse32` holds `<= 2.91e-5` up to `beta = 2.0`).

## 3. Verdict
- **`fused_householder_delta.py`: READY FOR `sm_86` BENCHMARKING** (monitor backward `16.7%` occupancy vs PyTorch ref).
- **`fused_sparse_gather_attn.py`: FIX `_padded_gather`/`_gather` `-inf` `NaN` guard + `.contiguous()` + `architecture_v3.py:1058,1062` BEFORE GPU LAUNCH.**
