# COLLAB-HOLOSPHERE-GPT6: Adversarial Experimental-Design, Numerical Stability & Prior-Art Red-Team

- **Council ID:** `COLLAB-HOLOSPHERE-OPTIMAL` (`#3062`, `#3070` — Reviewer 3)
- **Date (UTC):** `2026-11-25`
- **Target:** `PREREG_S114_SILISPHERE_FUSED_ENTITY.md` (`5fa927a0...`), `HOLOSPHERE_SILICON_GEOMETRY_MANIFESTO.md` (`c3897624...`), `su2_holonomy_scan_sm86.cu` (`8c9c40ff...`), `su2_holonomy_triton.py` (`d8626a45...`), `s114_fused_ops.py` (`21b62034...`), `test_s114_cpu_preflight.py` (`7405f44c...`), `ptxas_sm86_zero_spill_receipt.json` (`5312211a...`)
- **Provenance:** `opencode run --auto --archived -m opencode-go/gpt-6-luna`, strictly read-only on repository (`0` writes, `0` GPU touch), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), `SOP-11` zero-model-pollution prompt.

---

## Red-Team Executive Verdict

**Do not lock the final runs yet.** The preregistration has an incomplete control design and underspecified wall-clock/energy metrology. The implementation has promising algebraic structure, but the CPU preflight does not validate the CUDA or Triton paths, BF16 behavior, or several explicitly requested edge cases. I did not run tests or touch the GPU; this is a read-only source review.

## Blocking Experimental-Design / `CS-08` Confounds & Missing Controls

1. **E0 — No locked, reproducible baseline implementation or training recipe.** The preregistration names `RoPE-2D-Std` and `RoPE-2D-nGPT`, but does not freeze whether they use `torch.compile`, PyTorch SDPA’s FlashAttention-capable path or manual attention, fused AdamW, or a common optimizer/precision recipe (`PREREG_S114_SILISPHERE_FUSED_ENTITY.md:29-35, 41-50`). The new attention module calls `F.scaled_dot_product_attention` and sets its own nGPT scaling (`s114_fused_ops.py:870-879`), but does not establish that either baseline matches those choices.

   **Fix:** Freeze code/version, compile mode, attention backend, optimizer/fusion settings, precision, batch/token shapes, data order, gradient accumulation, and warm-up/measurement steps for every arm. Record actual tokens and optimizer updates alongside elapsed time.

2. **E0 — Wall-clock budget can drift with run order and thermal state.** `T_budget` is defined as the exact time for 600 baseline steps, but there is no randomized or interleaved run order, thermal stabilization, repeated calibration, or rule for calibrating each seed (`PREREG_S114_SILISPHERE_FUSED_ENTITY.md:42-47`). A laptop RTX 3080 can change clocks and power as it heats; a single sequential calibration can give later arms a different effective budget.

   **Fix:** Randomize/interleave arms and seeds; define a fixed cooldown/stabilization procedure; recalibrate baseline timing per session; log temperatures/clocks; report both elapsed time and tokens/updates completed. Set a tolerance for calibration variance and rerun invalid blocks.

3. **E0 — `Markov-MTP8` is a treatment confound, not an optional detail.** The full entity includes it, while the “Unlooped” arm has it only optionally; it adds parameters and train-time compute during a fixed-time budget (`PREREG_S114_SILISPHERE_FUSED_ENTITY.md:42-47`). The pass rule accepts any fused arm, so a win cannot be attributed to holonomy, Safe-Hopf looping, or the auxiliary head separately (`:48-55`). The preregistered prior result for MTP is itself substantial (`:12`).

   **Fix:** Lock a factorial ablation: baseline; baseline + MTP8; fused SU(2) without MTP8; fused SU(2) + MTP8; and, if relevant, Safe-Hopf on/off. Match parameters explicitly, and state whether auxiliary loss/FLOPs are included in the measured budget.

4. **E1 — Energy metric is not operationally defined.** The `mJ/tok` gate names NVML/Zone B but does not define synchronization, sampling interval, idle subtraction, warm-up, token count, or integration window (`PREREG_S114_SILISPHERE_FUSED_ENTITY.md:51`). Short batches can be dominated by idle power, and unsynchronized timing can omit queued GPU work.

   **Fix:** Specify synchronized start/stop boundaries, exact token denominator, sampling/integration method, warm-up, repetitions, and report both gross energy and idle-baseline-subtracted energy. Include variance and the raw power trace.

5. **E1 — H14c does not isolate the claimed cause or compare against associative alternatives.** The three arms compare RoPE, QK-only SU(2), and QKV plus inverse untransport (`PREREG_S114_SILISPHERE_FUSED_ENTITY.md:57-65`). The full arm changes both V transport and output untransport together; it lacks an associative non-unit/diagonal or SO(2)/U(1) phase control and a standard associative-scan control. It also does not separate those transport changes from cross-block mixing or group-representation choices. The covariant formula is plausible when each block carries the matching holonomy, but by itself does not demonstrate that non-Abelian composition—not another modeling or optimization effect—causes a tracking gain.

   **Fix:** Add separate V-transport and inverse-untransport ablations, plus a matched associative-scan and an Abelian phase/diagonal control. Document whether holonomies are shared across blocks/heads and where cross-block mixing occurs.

6. **E1 — Equal elapsed time is not equal training exposure.** The H14b gate compares BPB after a fixed time budget, so arms with different throughput can see different numbers of tokens and updates (`PREREG_S114_SILISPHERE_FUSED_ENTITY.md:42-50`). That is a legitimate systems objective, but it does not distinguish better learning per token from more training exposure.

   **Fix:** Keep equal-wall-clock as the primary systems result, and also report an equal-token or equal-update result, with tokens/updates shown per arm.

## Numerical Stability, BF16 & Implementation Traps

- **BF16 parity is not tested, and the returned holonomy is rounded.** The custom autograd wrapper computes in FP32 for non-FP64 inputs, but casts returned Q/K/V and `u_path` to the input dtype (`s114_fused_ops.py:299-341`). In BF16, a later inverse-untransport consumes the rounded path, so it is not an exact inverse of the FP32 path used to rotate values. The preregistered BF16 tolerance does not specify a quantization-aware reference or test (`PREREG_S114_SILISPHERE_FUSED_ENTITY.md:33-34`).

  **Fix:** Test the full BF16 path against a reference that reproduces the same casts, and separately measure covariance/inverse error. Consider retaining FP32 holonomy for the paired transport/untransport if exact cancellation is required.

- **`eps=0` makes zero-omega inputs singular.** `su2_exp_from_raw` forms `sin(theta)/theta` and normalizes with an epsilon floor (`su2_holonomy_scan_sm86.cu:103-115`); the backward repeats the division and normalization (`:375-386`). The public API accepts `eps` without requiring it to be positive (`s114_fused_ops.py:708-739`). With `eps=0` and `omega=0`, these operations can produce NaNs. Default positive epsilon avoids that specific case, but the contract should reject zero or define its behavior.

  **Fix:** Enforce `eps > 0` at the public API and test zero omega with the supported epsilon policy.

- **The custom CUDA/triton paths are not exercised by this preflight.** Tests invoke `backend="reference"` for parity and gradcheck (`test_s114_cpu_preflight.py:58-60, 89-108, 172-184`). The Triton test checks imports and symbol presence only (`:211-213`). Thus the CUDA warp carries, Triton tile carries, and their backward suffix scans remain unverified by this suite.

  **Fix:** Before GPU execution, add CPU mathematical tests of independently written scan/carry references at boundaries, then—when permitted—run kernel parity tests for lengths crossing warp, block, and Triton tile boundaries.

- **`sincosf_nospill` has an unstated input range.** Its range reduction converts the rounded quotient to `int` and uses it in the remainder (`su2_holonomy_scan_sm86.cu:85-100`). The tanh-bounded path keeps angles small, but raw mode has no corresponding bound. Large raw values can lose reduction precision or exceed the integer conversion’s useful range.

  **Fix:** State and validate the supported angle range; test range-reduction accuracy near quadrant boundaries and at the maximum supported angle. Do not treat the claimed approximation error as established by this source alone.

- **Triton’s tanh approximation is not identical to CUDA/reference for large inputs.** Triton clamps inputs to `[-10, 10]` before its exponential tanh approximation (`su2_holonomy_triton.py:91-98`) and uses that clamped value in a derivative formula (`:323-330, 358-361`). CUDA/reference use native `tanh` (`su2_holonomy_scan_sm86.cu:103-115`; `s114_fused_ops.py:176-184`). Differences should be checked at and beyond the clamp boundary, including gradient parity.

  **Fix:** Define whether the clamp is intentional; make forward and backward derivatives consistent with it, or use matching tanh semantics across backends.

- **The manuscript’s “exact” claims need floating-point qualification.** The scan normalizes after products (`su2_holonomy_scan_sm86.cu:186-192, 200-223`; `su2_holonomy_triton.py:39-46, 113-123`). Real quaternion multiplication is associative, but rounded floating-point multiplication plus per-stage normalization is not bitwise associative. Likewise “zero HBM traffic” describes arithmetic inside a multiply, not the scan’s global loads/stores. The manifesto’s exactness and no-traffic wording overstates what the implementation establishes (`HOLOSPHERE_SILICON_GEOMETRY_MANIFESTO.md:24-35, 37-40`).

  **Fix:** Say “mathematically associative” and report measured numerical error and actual memory traffic; reserve “exact” for algebraic identities, not floating-point execution.

## Preflight Test Gaps (`test_s114_cpu_preflight.py`)

- **T=33 is present, but only in the reference implementation.** The length list includes `33` (`test_s114_cpu_preflight.py:48-50`); this does not test the CUDA odd cross-warp carry or a Triton kernel boundary. Add direct carry-reference checks for forward and backward, including partial final warps/tiles.
- **Zero-omega gradcheck exists only for raw reference mode.** The test covers `angle_scale=None` at zero (`:99-108`), not the CUDA/Triton implementations, and not the bounded-tanh zero case.
- **H14c gradcheck is not an attention gradcheck.** The covariant test untransports the transported V directly (`:89-97`); the end-to-end attention test checks only finite gradients (`:197-210`). Add gradcheck for the inverse-untransport path and a small full covariant attention computation.
- **No non-contiguous input tests.** The suite supplies ordinary contiguous tensors. Add transposed/sliced Q/K/V/omega and path inputs, and verify the public wrappers’ contiguous handling and output/gradient parity.
- **No BF16 simulation.** The suite uses FP64 for gradcheck and ordinary default floating tensors for other tests (`:48-78, 80-127, 166-195`). Add explicit BF16-roundtrip tests, including long scans and inverse untransport.
- **No exact `cayley_acute` coefficient comparison.** The current clock checks angle bounds and norm preservation (`:186-195`), not that rational cosine/sine coefficients match the intended Cayley formula or the fused CUDA implementation. Add coefficient, forward, and gradient comparisons.
- **The receipt check is an integrity check, not an independent compiler audit.** It checks JSON fields and a source hash (`:221-227`); the receipt lists nine kernels and zero spills (`ptxas_sm86_zero_spill_receipt.json:5-79`). It does not itself establish compiler provenance or that the recorded build is the one used for a later benchmark. Preserve compiler/version output and tie build artifacts/logs to the source hash.

## Prior-Art & Claim Calibration Recommendations

- The preregistration appropriately labels warp scans, quaternion products, SLERP, transport, and MTP as established primitives, but does not provide citations supporting that framing or distinguishing the claimed contribution (`PREREG_S114_SILISPHERE_FUSED_ENTITY.md:16-22`). Add primary references for nGPT, associative scans/state-space models (including LRU/Mamba), DeltaNet/DeltaProduct and Householder state tracking, quaternion-valued networks, and FlashAttention.
- Calibrate novelty to the **specific implementation and measured result**: a particular sm_86/Triton fusion and a proposed adjoint implementation—not the general novelty of associative scans, quaternion holonomy, or a universal “silicon–geometry isomorphism” (`PREREG_S114_SILISPHERE_FUSED_ENTITY.md:18-22`; `HOLOSPHERE_SILICON_GEOMETRY_MANIFESTO.md:20-40`).
- The manifesto’s claims that unit norm prevents gradient explosion and that one warp computes an “exact” scan should be softened: unit-norm factors do not bound accumulated gradients, and finite-precision reductions are not exact (`HOLOSPHERE_SILICON_GEOMETRY_MANIFESTO.md:24-35`).
- The zero-spill receipt supports a compiler-specific, source-specific observation, not a general guarantee. Scope it to the recorded build/toolchain and keep it separate from speed, energy, and model-quality claims (`ptxas_sm86_zero_spill_receipt.json:78-93`; `PREREG_S114_SILISPHERE_FUSED_ENTITY.md:31-39`).
