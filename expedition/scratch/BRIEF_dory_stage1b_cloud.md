# Mission Brief: `@dory-stage1b-cloud` — Dory 2.0 4B `CrystalSpec v7` Stage-1B Option B+ (Nebius Traces + Modal H200 + Local RTX 3080 100+ tok/s Verification)

You are executing Raz's APPROVED Stage-1B Option B+ build for NVIDIA Nemotron Dory 2.0 4B (`CrystalSpec v7`), folding our verified `sm_86` kernels, `18.28 MiB` 4-head parallel MTP sidecar on `h_O`, and `@dory-lyap-su2-probe`'s exact `k=1..8` geometry findings into a laptop-native `100+ tok/s` lossless `k=4` checkpoint on this `8 GiB` RTX 3080 (`sm_86`).

## Hard Budget & Safety Guardrails (NON-NEGOTIABLE)
1. **APPROVED SPEND CAPS (HARD CEILINGS — ZERO SILENT RETRIES):**
   - **Nebius Token Factory:** strictly **`<= $2.00`** total (of `$87.00` balance). Enforce via SQLite spend ledger in `nebius_dory2_traces.py` BEFORE every API batch! Read `NEBIUS_API_KEY` solely from `$HOME/chabi/` inside your script at runtime — NEVER echo, print, commit, or write keys to any log/receipt!
   - **Modal H200:** strictly **`<= $1.80`** total (of `$32.6443` balance; hard `<= 1,050 s` wall-clock timeout, `retries=0`, explicit `app.run` teardown!). Verify exact H200 container image (`PyTorch + Triton >= 3.7.1 + fla-core >= 0.5.2`, `FLA_TILELANG=0`, FP32 `A_log`/`dt_bias`) cleanly on CPU/dry-run BEFORE launching the single paid H200 run.
2. **NO PUBLIC HF UPLOAD YET (`SOP-13`):** Stage finalized laptop weights ONLY locally under `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/` (`WEIGHTS=0` inside `$HOME/Projects/expedition/`!).
3. **LOCAL HOST GUARD (`K-06`):** Wrap ALL local RTX 3080 requantization and benchmarking commands in:
   `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds <N> -- ...`
   Enforce `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0` if available, init `cuda:0` pre-`reset_peak_memory_stats`, and verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` before exiting!
4. **R4 & H4 DISCIPLINE:** Zero bare `assert`s in shipped Python; `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on verification harnesses; zero `__pycache__`; zero Claude on any ML code; zero `/home/<user>` paths in reusable repo code.

## Starting Assets (Already Verified on Disk — Inspect First!)
- Preflight kit (`7/7` SHA256SUMS OK, `84/84` finite grads/step, `0` reload error):
  `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_kit/` (`eagle_mtp_dory2.py`, `stage1b_train.py`, `modal_dory2_stage1b.py`, `nebius_dory2_traces.py`, `test_stage1b_dryrun.py`, `preflight_math.py`)
- Preflight receipt: `$HOME/Projects/expedition/scratch/sprint_dec24/DORY2_STAGE1B_PREFLIGHT_RECEIPT.md`
- Stage-1A + E2E reports & `sm_86` kernels:
  `$HOME/Projects/expedition/scratch/sprint_dec24/DORY2_STAGE1A_REPORT.md`
  `$HOME/Projects/expedition/scratch/sprint_dec24/DORY2_E2E_CRYSTALSPEC_REPORT.md`
  `$HOME/Projects/expedition/scratch/sprint_dec24/DORY2_LYAP_AND_SU2_LLG_REPORT.md`
  `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_lyap_su2_probe/FINDINGS.md`
- Stage-1A local quantized weights: `$HOME/hf-releases/dory2-4b-crystalspec-stage1/`
- Live `sm_86` kernels & E2E engine (also in `Moissanite-Labs/kernels#43` & `Moissanite-Labs/quant#214`): inspect `scratch/sprint_dec24/dory2_e2e_crystalspec/`.

## Step-by-Step Execution Plan

### Step 1: Patch `stage1b_train.py` with `@dory-lyap-su2-probe`'s Exact Geometry Discovery
- **CRITICAL:** Real Dory 2.0 4B runs a `68.7 deg` exit rotation on `k=3 -> 4` (`L2: 398-446 -> 119`). **DO NOT** penalize `||h_4 - h_3||^2` (that fights the exit!).
- Instead fold:
  1. **Zero-FLOP directional alignment:** `0.02 * ||h_hat(k=1) - sg(h_hat(k=4))||^2` (lifts `k=1 -> k=4` agreement without disturbing `k=3->4` exit!).
  2. **Optional `k=5` clamped fixed-point stabilizer** (`~+6%` wall-clock — verify fits easily in `<= 1,050 s` H200 budget!): `0.05 * (||h_5_clamped - sg(h_4)||^2 + KL(p_5 || sg(p_4)))` so `h_4` becomes a true contracting fixed point for `k=5..8` test-time compute!
  3. Keep the core Stage-1B Option B+ objectives: **4-head parallel MTP sidecar on `h_O` (`18.28 MiB` W8)** (`~55%` weight / exact multi-step cross-entropy + teacher logit KL), **`k=1->4` self-distillation**, and **`0.15` aux `last_loop` stability loss** (preserving `100%` NIAH while trimming `1K->8K` AR flips).
- Re-run `test_stage1b_dryrun.py` on CPU (`3x -I`) to confirm `0` NaNs/errors after the patch!

### Step 2: Scale & Run Nebius Trace Synthesis (`<= $2.00` Hard Cap)
- Inspect `nebius_dory2_traces.py` (earlier preflight `--rounds 4` only generated 20 rows at `$0.068`).
- Scale the diverse prompt pool cleanly (reasoning/math, Python/C++/CUDA code, strict IFBench instruction-following, and `2K-8K` needle/summarization long-context traces) so we synthesize a rich, high-signal dataset spending **`~$0.80 - $1.60` (strictly `<= $2.00` hard cap)** using the best high-value open teacher available on Nebius Token Factory (`nebius_dory2_traces.py` + SQLite cost ledger).
- Save dataset JSONL + exact token/cost receipt under `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_run/nebius_traces/`.

### Step 3: Execute Single Hard-Capped Modal H200 Training Run (`<= $1.80`, `<= 1,050 s`)
- Verify Modal auth (`modal token` / app dry-check), container deps (`Triton >= 3.7.1`, `fla-core >= 0.5.2`, `FLA_TILELANG=0`, FP32 `A_log`/`dt_bias`), and upload Nebius traces cleanly to Modal Volume (or mount).
- Run ONE single hard-capped H200 training job (`retries=0`, wall timer hard stop at `980 s` so checkpoint save + artifact export ALWAYS finishes well under `1,050 s` / `$1.80`!).
- Train:
  - Full 4-head parallel MTP sidecar (`18.28 MiB` at W8) on `h_O` (all 4 heads `t+1..t+4` trained jointly on Dory `k=4` trajectories + Nebius traces!),
  - Lightweight LoRA / targeted adapter on Dory's `I`/`R`/`O` & `last_loop` layers (merged cleanly back into BF16 weights on H200 before download, OR saved cleanly as exact merged safetensors + separate `mtp4_sidecar.safetensors` so our laptop streaming quantizer produces a single drop-in Apache-2.0 checkpoint!).
- Download trained `mtp4_sidecar.safetensors`, merged/adapted checkpoint (or delta adapter), `STAGE1B_METRICS.json`, and exact Modal billing/wall-clock receipt to `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/` (metadata/JSON in `scratch/sprint_dec24/dory2_stage1b_run/`). Clean up temporary Modal volumes/files if needed so zero ongoing storage burn!

### Step 4: Laptop RTX 3080 Requantization, Equal-Byte W8 Ablation, & `CrystalSpec v7` Integration
- Using `host_resource_guard.py --min-mem-gib 12 --require-gpu-idle`, stream-requantize the Stage-1B Dory checkpoint to `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/` (also quantizing the 4-head MTP sidecar to W8 `~18.28 MiB`!).
- **Quick Equal-Byte W8 Ablation (`kaizen-delta-13` finding):** Compare Stage-1A's W8 sensitivity map vs also promoting `GDP L0.out_proj` (`264.73x` uniqueness) & `L18.z_proj` (`120.07x`) to W8 (same VRAM envelope `<= 4.2 GiB` peak!) on held-out `WT2/C4/Math` PPL; ship whichever strictly dominates!
- Wire the `18.28 MiB` W8 4-head parallel MTP sidecar directly into `dory2_crystalspec_engine.py` (using our verified `dory2_mixed_sm86.cu` W8 GEMV + `M=5` parallel verification + lossless exact rejection sampling against full `k=4` target logits!).

### Step 5: Comprehensive Real RTX 3080 Benchmark & Honest Law-4 Verification
Measure on THIS `8 GiB` RTX 3080 (`sm_86`) with real NVML power/energy telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + ambient/thermal disclaimer):
1. **Exact Lossless `k=4` Parity:** Verify **`0/N` exact token mismatches** (greedy + sampled exact rejection) between plain `k=4` and `MTP-4 + CrystalSpec v7` across diverse prompts (math, code, prose, chat).
2. **Real E2E Throughput & Acceptance Length:** Measure `tok/s`, `E[L]` (mean accepted tokens per verify step), draft latency (`ms`), verify latency (`ms`), peak VRAM (`GiB`), and `J/tok` across:
   - Exact `k=4` fused baseline (`56.57 tok/s` Stage-1A reference),
   - **Exact Lossless `k=4` + 4-Head Parallel MTP (`CrystalSpec v7` flagship!)**,
   - **Adaptive `direct_margin` + 4-Head Parallel MTP** (record exact `k_bar` & agreement %).
3. **Quality & Long-Context Benchmarks (Stage-1A vs Stage-1B):**
   - Held-out `WT2`, `C4`, `Math`, `WT2-1024` PPL ratios vs BF16 reference,
   - `1K / 2K / 4K / 8K` `last_loop` NIAH (`20/20` + `2/2` needle) and AR top-1 flip rate (did Stage-1B reduce the `3.13% -> 11.72%` drift?),
   - `k=1..8` native & clamped PPL + Lyapunov $\lambda_L$ (did the `k=5` fixed-point term tame `k=5..8` blowup?),
   - `k=1 -> 4` top-1 agreement % (did `0.02` directional alignment improve `87.28%`?).

### Step 6: Receipts, `SHA256SUMS`, & Clean Board Handoff
- Write full report: `$HOME/Projects/expedition/scratch/sprint_dec24/DORY2_STAGE1B_REPORT.md`
- Write compact `<=30L` findings: `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_run/FINDINGS.md`
- Write JSON metrics: `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_run/STAGE1B_E2E_BENCH.json`
- Generate and verify `sha256sum -c SHA256SUMS` in `dory2_stage1b_run/` (and `hf-releases/dory2-4b-crystalspec-stage1b/SHA256SUMS`).
- Verify `nvidia-smi < 50 MiB`, `WEIGHTS=0` in `expedition/`, `0` `__pycache__`.
- Post concise `<=8L` `[done]` message to `@coordinator` with exact Modal/Nebius spend, lossless `k=4` `tok/s`, `E[L]`, `0/N` parity, PPL/NIAH/`k=1..8` numbers, `FINDINGS.md` path + SHA-256, then call `swarm_wait`.
