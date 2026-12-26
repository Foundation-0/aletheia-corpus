# Pre-GPU Red-Team Verdict: `wd_csd_triton_decode/` (`#8532`)

**Verdict:** **`GO_KERNELS` / `FIX_FIRST_BENCH`** — `fused_wd_csd_decode.py` (`454L`, `0` bare asserts) passed every live CPU `TRITON_INTERPRET=1` adversarial check with **0 bound violations and 0 `NaN`s**, while `bench_wd_csd_decode_gpu.py` (`374L`, `0` bare asserts) & `SHA256SUMS` need 3 minor fixes before live RTX 3080 execution.

## 1. Kernel Stress Audit (`fused_wd_csd_decode.py`, `TRITON_INTERPRET=1`, CPU-only)
- **PASS (`GQA 32/8, B=2, N=257` strided & `INT8`):** Strided non-contiguous `Q/K/V`, `BC=64`, `split_k=16`, mixed `lengths` across `{0, 1, 256, 257}` (no BF16 index rounding: `int32`), both `MODE=1` (cluster `INT8`) & `MODE=2` (per-token `INT8`) -> `min_slack=1.829e-3`, `max_kept_err <= 2.93e-7`.
- **PASS (`C=145` partial `TILE=16` & `PACK=128` + `N=515` `lengths={0,256,257,513,514,515}`):** `min_slack >= 6.73`, `max_kept_err <= 6.46e-8`.
- **PASS (`margin=inf` + `length=0`, zero keys in `INT8`, `_LIMIT=2^50` × `scale=4096`):** `0` `NaN`s (`safe_m` guards `-inf`, `keep` masks out `c*BC < length`), `max_err <= 9.15e-8` / `0.0`.
- **Real `Dory` CPU check (`real_dory_cpu.py`, `4.70s`):** `fold_linf = 9.992e-16`, `attn_linf = 1.913e-8`, `o_proj_linf = 0.0`, **`pruned=0/768 (0.00%)`** on raw direct L5 embeddings (`88.87%` pruning & `8/8` needles are on the `synthetic correlated` passkey arm).
- **Integration Note (`inv_res`):** `_wd_csd_screen_kernel` certifies strictly against **post-fold stored** `(Q', K')`. If auditing against *pre-fold* `Q_raw @ K_raw^T`, add `inv_res * ||q||_2 * max_k ||k||_2` (per `#8530`, since `fold_nope` permits `|L_q L_k_inv - I|_inf <= 1e-12`).

## 2. `FIX_FIRST` & Checklist on `bench_wd_csd_decode_gpu.py` & `SHA256SUMS`
1. **`[FIX_FIRST]` `SHA256SUMS` Self-Invalidation (`SHA256SUMS:3,5`):** `SHA256SUMS` hashes `astra63_triton.log` & `R4.stdout`. Keep static code/test hashes in `SHA256SUMS` and write live GPU logs to a separate untracked/separate-manifest file (e.g. `live_sm86_bench.jsonl`) so `sha256sum -c SHA256SUMS` stays green post-run.
2. **`[FIX_FIRST]` Missing `Dory-2.0-4B` L5 GPU Arm (`bench_wd_csd_decode_gpu.py:329`):** Currently runs `inputs="synthetic_correlated"` (`8K..128K`) only. Add a `--dory-l5` real-checkpoint arm (calibrated clustered L5 KV/Q) alongside synthetic passkeys.
3. **`[FIX_FIRST]` `NVML` Cadence & `cuda:0` Warmup (`L131, L270`):** `energy()` samples `nvml.power_mw()` synchronously once per ~25 ms batch (`~40 Hz`, not `100 Hz` threaded) and mixes NVML call time into `last-start` (harmless if `nvml_counter` works, coarse fallback if not); also allocate `torch.empty(1, device="cuda")` *before* `torch.cuda.reset_peak_memory_stats()` at `L270` so `n=8192` peak VRAM excludes first-time CUDA context init.
4. **`[Check on GPU]` `SDPBackend.FLASH_ATTENTION` + `enable_gqa=True` (`L280`):** Verify `torch 2.15` FA2 supports `L_q=1, enable_gqa=True` on `sm_86`, or fall back to `(SDPBackend.FLASH_ATTENTION, SDPBackend.EFFICIENT_ATTENTION)`. Forked `EXIT_VRAM_MIB < 50` & `torch.cuda.synchronize()` timing are clean.
