# Brief: Track S185b (`EXP-Q83b` — `Silqing` Form B Stage-2 Silicon Polish & Gate-Breaker)

**Role:** Bare-Metal CUDA `sm_86` + `i9 AVX-512` Stage-2 Optimization & Verification Probe (`profiles/probe.md`, Invariants 1–9).
**Model:** `gemini-4-hydrogen-xhigh` ONLY (HARD `NO-CLAUDE-ON-RL-OR-INFERENCE` rule).
**Workspace:** Create clean sibling directory `$HOME/Projects/expedition/track-s185b-silqing-formb-s2/` (keep `$HOME/Projects/expedition/track-s185-silqing-formb-native/` Stage-1 files strictly immutable!).
**Zero-Reconvert Reuse:** Reuse the already-packed `11.239 GiB` `.slqi` binary at `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` (`0.0 s` pack time; `WEIGHTS=0`, `ELF=0`, `PYCACHE=0` in `$HOME/Projects/expedition/`).

## 1. Stage-1 Ground Truth (`Track S185` Baseline to Beat)
Stage-1 ALREADY achieved:
- `32/32` `sm_86` kernels `<= 48` regs, `0 B` spill, `0` SASS `LDL`/`STL`, `0`-ULP `tree_reduce`, `0.0` GPU-vs-AVX-512 parity (`3bpw` & `4.5bpw`), `0.0` Cayley drift, `1.795%` Woodbury overhead, `3/3` SEC + `3/3` DED `SafeHalt` + `1/1` IRIS, `0` SECDED errors, `0` Kirchhoff imbalance, `0 B` dynamic VRAM delta, `6.186 GiB` VRAM, `0.0` `P223c` collapse diff.
- `B=1 K=3`: **`21.39 tok/s`** (`5.93×` faster than Form A's `3.608 tok/s`), **`2.4799 J/tok`** (`-78.7%` vs Form A `11.67 J/tok`, `53.03 W`, `66.0 °C`), `HYST_2` hit rate `91.71%`; `B=1 Adaptive`: `26.00 tok/s`; `B=1 K=1`: `32.25 tok/s`; `B=16 K=3`: `43.27 tok/s` (`1.416 J/tok`, `98.58%` chatter cut).
- Riccati `[6..17]`: `K=4 WT2 2.886 -> 2.686`, `K=4 CD 1.490 -> 1.035`, `l17_k4_cos -0.0008 -> +0.843`, `s97_leak = 1.65e-7`, `k3_wt2_drift = 0.0008` nats.

## 2. Exact Four Stage-2 Engineering Fixes (Surgical Root-Cause Closure)

### Fix A — `KG-SQB1` Bit-Tight Parity (`b1_max_logit_err <= 1e-3`, `b16_max_logit_err <= 1e-3`)
- Diagnose why Stage-1 had `b1_max_logit_err = 0.0119` (`cos=1.000000`) and `b16_max_logit_err = 0.782` (`cos=0.999985`).
- Apply the verified `S184b` precision pattern: exact FP32 accumulation in `dp4a22` GEMV/GEMM, RMSNorm, residual adds, and `B=16` batched expert/attention strides (fixing any BF16 intermediate truncation or batch-index/tile-accumulation bug) while maintaining `<= 48` regs, `0 B` spill, `0` SASS `LDL`/`STL`. Target `max_logit_err < 5e-4` on BOTH `B=1` and `B=16` (`cos > 0.9999999`) with `100%` top-1 token match vs FP32 reference!

### Fix B — `KG-SQB2` Monna `2^7=128` Ultrametric `HYST_2` (`P231a` / `EXP-Q84a`) + Real-Router Lookahead (`recall >= 0.85`, `chatter_cut >= 0.90`)
- **Chatter Cut (`65.93% -> >= 90%` on `B=1`):** Integrate `P231a` (`0thernes/ultrametrica`) `Monna 2^7=128` dyadic ultrametric buddy-clustering / tuned hysteresis margin (`hyst_margin >= 3` + loop-pass pinning of hot `[6..17]` experts) into `HYST_2` so `B=1` `hyst2_chatter_cut >= 0.90` while keeping `hyst2_hit_rate > 0.88` and `kirchhoff_imbalance == 0`.
- **Router Prefetch Recall (`44.69% -> >= 85%`):** Replace the weak proxy prefetch predictor with **exact `l-1` normalized-residual × true `W_router[l]` lookahead + previous-pass (`p-1`) active-expert union on loop passes `p >= 1`**, verifying live measured `router_prefetch_recall >= 0.85` and `cold_stall_frac <= 0.35`.

### Fix C — `KG-SQB3` Contractive Riccati-Cayley Period-2 Cure + Held-Out Calibrated Adaptive Halting
- Keep `bulk_experts_modified == 0`, `backprop_bytes == 0`, `s97_keep_leak_rel <= 1e-6`, `k3_wt2_drift <= 0.02` (zero perturbation on native passes `p <= 2`, optionally loading verified `S183d` ES-tuned `[6..17]` `BF16` loop controllers if strictly beneficial and verified!).
- On extrapolation passes (`p >= 3`, `K=4/5`), apply a **provably contractive Riccati-Cayley increment damper** $h^{(p+1)} = h^{(p)} + \eta_p Q_{\text{Cayley}}(\alpha)\Pi_{\text{keep}}(F(h^{(p)}) - h^{(p)})$ calibrated ONLY on a disjoint calibration slice (NEVER tuned on eval prompts — Law 3!) so that on held-out eval prompts:
  - `k3_k4_k5_max_rho_hat < 0.618034`, `max_step_ratio < 1.5`, `min_exit_cos >= 0.75`, `l17_k4_cos >= 0.85`,
  - `K=4` NLL strictly beats `S183c` across ALL THREE (`WT2 < 2.8860`, `CD < 1.4903`, `GSM < 1.2832`)!
- For Adaptive Halting (`K in {1..5}`), calibrate an **entropy / residual-stability gate** strictly on a disjoint calibration slice (checking `K=2` early-exit only on low-entropy/converged tokens, keeping `K=3/4` on high-entropy tokens!) and evaluate honestly on held-out `WT2`/`CD`/`GSM`. Report the exact honest Pareto table (`mean_K` vs `WT2_drift` vs `CD` vs `GSM`); if `mean_K <= 2.4` cannot achieve `wt2_drift <= 0.02` without weight edits, report that structural boundary honestly (Law 4, zero leakage/faking!).

### Fix D — `KG-SQB4` Profile-Driven Silicon Speedup (`B=1` & `B=16` Bottleneck Elimination) + Live NVML Telemetry
- **Step 1 (5s Profile):** Measure exact Stage-1 `ms/tok` breakdown for `B=1 K=3` and `B=16 K=3` (attention, hot GPU experts, cold AVX-512 experts, PCIe transfers, host launch/sync).
- **Step 2 (Kernel & Batch Fusion):**
  1. Vectorized `uint4` (128-bit) coalesced loads in `A_16` `dp4a22` GEMV + persistent multi-expert single-launch kernel per layer (all active hot top-$k$ experts in 1 launch!) + fused RMSNorm/RoPE/residual.
  2. **Token-by-Expert Bucketed Batched GEMM (`B=16`)**: group the `16 × 8 = 128` expert invocations by expert ID so hot experts execute as batched GEMM tiles instead of `16` serial GEMVs, while cold experts execute in parallel across `i9 AVX-512 B*=2` worker threads asynchronously overlapped with GPU streams via double-buffered pinned staging!
  3. CUDA Graph capture on static dense/controller hot segments where profitable.
- **Step 3 (Honest Hardware-Ceiling Accounting):** Measure real `B=1 K=3`, `B=1 Adaptive`, `B=1 K=1`, `B=16 K=3` throughput (`tok/s`) and 4-field NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_temp_c`) with `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer. Compute and log the exact measured RTX 3080 Laptop memory-bandwidth ceiling (`d2d_gb_per_s` / active GB per token) so any laptop-hardware ceiling is reported with complete Law-4 honesty (never inflating numbers).

## 3. Strict Guardrails & Execution Protocol (`probe.md` Invariant 9)
1. **Preregister First:** Lock `PREREG_W22_SILQING_S2.json` BEFORE the live GPU verification pass (preserving exact `KG-SQB1..4` definitions + recording its SHA-256).
2. **Host Single-Loader Guard (`K-06`):** Wrap ALL GPU runs (`--profile`, `--selftest-gpu`, `--run-live-gpu`) with:
   `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --min-mem-gib 12 --require-gpu-idle --exec -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...`
   (Never exceed 1 clean full verification pass after compile + fast `<= 15s` profile/selftest passes!)
3. **Zero-Regression Verification:** Verify `<= 48` regs, `0 B` spill, `0` SASS `LDL`/`STL`, `0`-ULP `tree_reduce`, `3/3` SEC + `3/3` DED + `1/1` IRIS, `0.0` AVX-512 vs GPU diff, `3x -I` CPU unit-test parity (`-I -B`, `-I -O -B`, `-I -B -W error`), per-file `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <FILE> --safety-scan` PASS (zero home-path leaks!).
4. **Atomic Verdict Before Teardown:** Flush `partial_metrics.json` incrementally and write `STAGE2_VERDICT.json` + `STAGE2_REPORT.md` atomically **BEFORE** CUDA teardown (`del ...; torch.cuda.memory_allocated()==0`; never run `nvidia-smi` inside active CUDA Python; verify external `nvidia-smi < 50 MiB` post-exit; remove any `.so`/compiled ELF binaries from `$HOME/Projects/expedition/track-s185b-silqing-formb-s2/` via `make clean` before finishing so `ELF=0`, `WEIGHTS=0`, `PYCACHE=0`!).
5. **Mandatory Board Receipt:** ALWAYS call `post_message` with a crisp `<= 10`-line `@coordinator [done]` summary (verdict, `KG-SQB1..4`, exact parity/speed/NVML/Riccati metrics, `STAGE2_VERDICT.json` SHA-256, `ELF=0`/`WEIGHTS=0`/`audit-check=PASS`), then park on `swarm_wait` for `SOP-17` retirement! Never end your turn silently without posting to the board.
