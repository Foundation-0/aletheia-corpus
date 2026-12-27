You are completing and sealing Round 2 of the real-model certified sparse attention investigation on RTX 3080 Laptop (`civ_strike8_aabb_real_sparse_attn`) AND testing a targeted cross-domain breakthrough hypothesis (`H_64 + D_64` orthogonal quantized-K certified screening) directly on our ALREADY-SAVED real `Qwen2.5-{0.5B, 1.5B, 3B}` replay tensors!

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike8_aabb_real_sparse_attn/`

### Phase A — Seal Completed 3-Model Full-Corpus Receipts (CPU only, ~2 min)
1. Notice `replays/corpus-0.5B-4096.json`, `replays/corpus-1.5B-4096.json`, AND `replays/corpus-3B-4096.json` are ALL now complete on disk (the `3B` run finished cleanly after the prior worker timeout with `memory_allocated = 0`, `POST_EXIT_VRAM_MIB = 2`)!
2. Assemble all three into `deliverable/corpus.csv` (and update `deliverable/explorer.html` / `deliverable/METHODS.md` if needed so there are zero stale placeholders).
3. Replace the `FULLCORPUS` placeholder in `deliverable/FINDINGS_AABB_REAL_MODEL.md` with the exact `0.5B`, `1.5B`, and `3B` full-corpus results (tokens/segments, prune %, KL, PPL delta, top-1 agreement, zero-drop control). Keep `FINDINGS_AABB_REAL_MODEL.md` `<= 42 lines`, brutally honest, zero internal IDs, zero `/home/` paths, zero em-dashes.

### Phase B — Breakthrough Braid: Orthogonal `H_64 + D_64` Quantized-K Certified Screening (`HQK`)
In Phase A / `FINDINGS_AABB_REAL_MODEL.md`, we proved why pure geometric envelopes fail on real `Qwen2.5` decode:
- Ball (`0.34%`), AABB (`1.14%`), Two-Box (`2.27%`) suffer `30.26 / 16.17 / 12.58` logits of geometric slack across `B=16` RoPE-rotated temporal keys, whereas the exact per-head mass frontier allows `64.29%` (up to `74.4%–79.3%` at `32K`) pruning!
- Meanwhile, skipping `V` alone still reads 100% of BF16 `K` (`0.146 ms` vs `0.102 ms` Dense Triton on `3B`).

**Test this exact mathematical inversion on our saved `replays/Qwen2.5-{0.5B, 1.5B, 3B}-{4096, 8192, 16384, 32768}.pt` tensors:**
1. Apply an orthogonal Hadamard + Rademacher sign transform (`H_64 + D_64` on each `d_head = 64` or `128` block-64 chunk; `q' = H_64 D_64 q`, `k' = H_64 D_64 k`, preserving `q·k = q'·k'` identically up to rounding!).
2. Quantize rotated keys `k'` per token at bit-widths `b in {2, 3, 4}` bits (symmetric or affine per-token or per-64-group scale — compare both!) and store the EXACT per-token (or per-block) residual norm `r_t = ||k'_t - k̂'_t||_2` (and compare Cauchy-Schwarz `||q'||_2 * r_t` vs Hölder `||q'||_1 * ||e_t||_inf` vs orthogonal-subspace residual bounds!).
3. For any query `q`, compute the **100% CERTIFIED upper bound** on every block's peak logit (and exact certified lower bound on the partition function `Z` using the running max / lower bounds on unpruned tokens):
   `U(q, t) = q'·k̂'_t + ||q'||_2 * ||e_t||_2` (with exact FP64 rounding slack accounted for!).
   Then certify which `B=16` (or `B=32`/`B=64`) blocks can be dropped with `0` FP64 bound violations (`<= epsilon` attention mass error at `epsilon = 0.01, 0.005, 0.001`) WITHOUT reading full-precision `K` or `V` for pruned blocks!
4. **Evaluate HONESTLY across all saved real `Qwen2.5-{0.5B, 1.5B, 3B}` replays (`4K..32K`):**
   - Measure mean slack (logits) at `b = 2, 3, 4` bits (with and without `H_64 + D_64` rotation — prove the exact kurtosis/outlier gain of `H_64 + D_64`!).
   - Measure exact certified `K_res + V` block pruning rate at `epsilon = 0.01` vs Ball (`0.34%`), AABB (`1.14%`), Two-Box (`2.27%`), True-Peak (`44.44%`), and Mass Oracle (`64.3%–79.3%`)!
   - Verify `0` FP64 certificate violations across ALL heads and blocks, plus adversarial synthetic needle (`100%` recall) and Gaussian (`0` false drops) controls!
5. **Conditional RTX 3080 Triton Kernel Strike (ONLY if `b in {2, 3, 4}` achieves `>= 30%` certified block pruning at `32K` on real `Qwen2.5-3B`!):**
   - If `HQK` achieves `>= 30%` real-model certified pruning at `32K`, build and benchmark a real fused Triton decode kernel (`2-bit` or `4-bit` packed `K_q` screen + sparse `K_full, V` gather/accumulate!) vs Flash SDPA and Dense Triton on RTX 3080 (`Qwen2.5-1.5B` & `3B` at `16K` and `32K`), collecting latency AND NVML gross GPU power/energy (with proper board-power disclaimer).
   - **GPU GUARD (STRICT):** Wrap EVERY GPU run via:
     `time env PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=0 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 300 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B <script>`
   - Verify `memory_allocated == 0` and `nvidia-smi < 50 MiB` after EVERY GPU command.
   - If `HQK` does NOT achieve `>= 30%` real pruning (or if fused Triton still doesn't beat Dense Triton on wall-clock), report the EXACT certified slack floor & bandwidth crossover `b*` honestly!

### Phase C — Seal Everything Cleanly
- Write `deliverable/FINDINGS_HQK_BRAID.md` (`<= 38 lines`) summarizing the `H_64 + D_64` quantized-K slack/pruning/speedup (or exact obstruction!) table.
- Update `deliverable/SHA256SUMS` covering all files in `deliverable/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes `100%`!
- Confirm zero `__pycache__`, zero bare `assert`s in deliverable verification scripts, and `nvidia-smi < 50 MiB` at exit.
