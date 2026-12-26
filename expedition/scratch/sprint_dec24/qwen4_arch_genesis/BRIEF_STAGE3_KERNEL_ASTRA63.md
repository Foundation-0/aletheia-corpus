# Stage-3 Breakthrough Kernel Engineering (`Fused fc_static_deep`, CPU-Only Authoring + Mathematical Equivalence Proofs)

**Mission:** Shatter the Transformer Pareto frontier on RTX 3080 (`sm_86`)! Stage-2 proved `fc_static_deep` (`4L` `Conv4 + Householder-Delta` + `1` global attention @ `L=3`) ALREADY achieves **`1,195.2 B/s` 4K CUDA-Graph decode (`2.023x` CUDA-Graphed `Llama`, `7.92x` `Qwen4-Mini`, ZERO sparse pruning!)**, `#1` Same-Data (`2.122`), `#1` 4x OOD `LM@1024` (`1.444` vs `Llama 2.729`), and `1.000` `arith_binary@1024`. Its SOLE training bottleneck was Python-chunked `HouseholderDelta` (`0.64 TFLOP/s` vs `Llama 2.70 TFLOP/s`, `4.21x` gap), and its sparse decode bottleneck was FP64 dense masking (`82.6 B/s`).

**STRICT CONSTRAINTS:**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`) FOR THIS TURN!** Another worker currently owns the RTX 3080 GPU — DO NOT run any CUDA/GPU kernel execution yet! Author production-ready Triton kernels, pure-PyTorch FP64 zero-shared-code references, exact backward derivations, and CPU structural/algebraic verification suites so the instant GPU frees we run 1-round blinded audit + live `sm_86` silicon verification!
- **ZERO Claude (`H4=0`).** ZERO `lake build`. ZERO `git push`.

## Primary T0 Inputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage2_fcnet_v2/architecture_v2.py` (esp. `HouseholderDelta` L398–435 and `fc_static_deep` L1350+)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage2_fcnet_v2/STAGE2_GPU_VERDICT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOP27_WHY_PEEL_DELTA35_STATIC_DISPATCH.md`

## Deliverables under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_fused_fc_static_deep/`
1. **`fused_householder_delta.py` (Fused Triton Forward + Backward Chunked Householder-Delta, `β ∈ (0, 2)`):**
   - Eliminate ALL `nc`-step Python loops and ALL `torch.linalg.solve_triangular` calls!
   - Implement exact intra-chunk WY / forward-substitution in Triton SRAM registers (`chunk_size = 32` or `64`, statically unrolled via `tl.static_range`, coalesced `sm_86` memory access, zero bank-conflict padding where applicable), plus exact autograd `Function` backward pass (exact adjoint of chunked Householder-Delta `(I - β k k^T)` state recurrence!).
   - Hard-pin the Hopper compatibility guard (`FLA_TILELANG=0` + Triton version check `>=3.7.1` on `sm_90+`, cleanly supporting local `sm_86` Triton installed in `$HOME/.venvs/aletheia-gpu/bin/python3` — check exact installed Triton version on CPU via `import triton; print(triton.__version__)`!).
   - Include a pure-PyTorch FP64 exact zero-shared-code reference (`householder_delta_ref_fp64`) AND a fast compiled PyTorch fallback (`householder_delta_chunk_vectorized` with exact Neumann/block-triangular unroll) so we can verify **exact algebraic forward + backward gradient parity on CPU in FP64 (`max_abs_err <= 1e-12` between recurrent definition, WY chunk form, and adjoint backward!)** RIGHT NOW without touching the GPU!
2. **`fused_sparse_gather_attn.py` (Fused Triton BF16 Certified-Cluster Sparse-Gather Decode Kernel):**
   - Lower the verified spherical K-means certified cluster pruning (`51.6%` clusters / `46.4%` tokens skipped with `0/576` bound violations in Stage-2!) onto a real **sparse-gather Triton decode kernel** that loads ONLY surviving cluster K/V indices contiguously from HBM into SRAM — ZERO dense `O(T)` FP64 masking!
   - Pair with an exact FP64 zero-shared-code certified bound verifier (`verify_sparse_gather_cert_fp64`) proving `||o_sparse - o_dense||_inf <= eps_cert` and `argmax` preservation on synthetic & long-context (`T=4096, 16384, 32768`) CPU fixtures, plus exact HBM-traffic crossover math proving how `2.023x` 1-layer KV × `>=2x` certified cluster skip compounds into `>=3.5x–4.5x` decode speed at `16K–32K` / `>=30M` scale!
3. **`test_stage3_kernels_cpu.py` + `KERNEL_DESIGN_AND_PROOFS.md`:**
   - Run `3x` R4 CPU verification (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`, `0` bare asserts!) confirming: (a) exact `<=1e-12` FP64 forward & backward gradient parity (finite-difference + analytical adjoint!), (b) Triton AST/syntax/import clean check against the local venv's exact Triton version, (c) sparse-gather certified error bound `0` violations across `100` random seeds & edge cases (`K_surv=0`, `K_surv=1`, `K_surv=all`, extreme temperatures), and (d) exact `sm_86` roofline calculation predicting Stage-3 TFLOP/s & decode speedup!
   - Write `SHA256SUMS` + concise `<=25L` receipt `STAGE3_KERNEL_ASTRA_RECEIPT.md`.
