# Brief: `@dory-e2e-fuse` — Dory 2.0 4B End-to-End `CrystalSpec v7` Laptop Engine (`LPI-339b`, `$0.00` Cloud)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `profiles/probe.md`.
**Hard Constraints:** Clean-room Apache-2.0 ONLY (`0` Neutrino code/bins, `0` Claude/Anthropic models or code — strict `H4`), `$0.00` cloud spend (local RTX 3080 Laptop `8 GiB` `sm_86` ONLY), `WEIGHTS=0` in `expedition/` (all weights stay under `$HOME/hf-releases/dory2-4b-crystalspec-stage1/` or HF cache), `PYCACHE=0` (`python3 -I -B`), `0` bare `assert`s, `3x -I` R4 clean (`-I -B`, `-I -O -B`, `-I -B -W error`).
**Host Safety (MANDATORY):** Wrap ALL GPU scripts inside:
`systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 -- env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1800 -- ...`
Always verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` on teardown, and record real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`).

## Verified Inputs on Disk
1. Real Stage-1A `CrystalSpec` checkpoint & standalone `auto_map`:
   - `$HOME/hf-releases/dory2-4b-crystalspec-stage1/` (`model.safetensors` `2.8405 GiB`, sha256 `fdfd623b5182`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_stage1a/` (`configuration_dory2.py`, `modeling_dory2.py`, `chat_template.jinja`, `DORY2_STAGE1A_METRICS.json`, `DORY2_STAGE1A_QUANT_BENCH.json`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_STAGE1A_REPORT.md`
2. Verified clean-room `sm_86` CUDA kernels & `<10.1 us` CPU draft engine:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_sm86_kernels/` (`dory2_w4a16_gemv_sm86.cu`, `suffix_draft.c`, `dory2_fast_draft.py`, `FINDINGS.md`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_SM86_KERNELS_REPORT.md`
3. Architecture & memory ledger:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_GAUGE_REPAIR_AND_FT_BLUEPRINT.md`

## Objectives (Output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_e2e_crystalspec/`)

### 1. Precision-Matched `sm_86` Mixed W4A16 + W8A16 + `split_k` + Exact Zero-Skipping Sparse `relu^2` `down_proj` CUDA Kernels (`dory2_mixed_sm86.cu`)
- Inspect the EXACT precision layout (W4 vs W8 vs BF16) of `$HOME/hf-releases/dory2-4b-crystalspec-stage1/model.safetensors`.
- Extend `dory2_w4a16_gemv_sm86.cu` cleanly into `dory2_mixed_sm86.cu` with:
  - **(a) W8A16 GEMV/GEMM kernel** matching all W8 tensors (`lm_head`, `uniq_top6` / pinned `down_proj`, GDP/GQA/cond if W8) at `>= 85%` RTX 3080 bandwidth and `0` PTXAS spills.
  - **(b) Static-workspace `split_k > 1` for `M = 2..8`** (eliminating the `M=4..8` `split_k=1` bottleneck identified in Kaizen) + `G6`-WMMA for `M = 16`.
  - **(c) EXACT Zero-Skipping Sparse `relu^2` `down_proj` Kernel (`TWCR-v1` Breakthrough):** Real Dory 2.0 4B hits **`90.04%` exact zeros** after `relu^2(up(x))` across 23 MLPs (`56` MLP executions per `k=4` token!). Build an **exact (zero approximation error)** GPU-resident active-column/block-void-skipping `down_proj` kernel (0 host sync!) that skips zero `relu^2` activations on W4A16 and W8A16 `down_proj` weights. Verify exact numerical parity vs dense (`<= 1e-3` FP16 / `<= 1e-2` BF16) AND report real-activation microbenchmark speedup (`ms` and effective `GB/s`)!

### 2. Full End-to-End Fused & CUDA-Graphed Dory 2.0 4B Decode Engine (`dory2_crystalspec_engine.py`)
- Wire `dory2_mixed_sm86.cu` + sparse `relu^2` `down_proj` + fast recurrent GDP/Conv1D/NoPE decode + **CUDA Graph capture** for `M=1` decode AND `M=2, 4, 8` multi-token verification with static KV + GDP + Conv1D buffers directly on the real `$HOME/hf-releases/dory2-4b-crystalspec-stage1/` weights.
- **Correctness & Footprint Gates:**
  - Compare live logits & greedy generation vs Stage-1A eager W4A16 baseline (`7.95 tok/s` at `k=4`) across real math, code, and prose prompts (report exact `max_logit_diff`, `cos`, and `%` greedy token match).
  - Peak GPU VRAM `<= 4.2 GiB` (`nvidia-smi`), leaving `>= 3.8 GiB` free on `8 GiB` RTX 3080.

### 3. 100% Lossless Self-Speculative Loop Drafting (`k=1->4` & `k=2->4`) + `<10.1 us` SuffixAutomaton + `direct_margin` Adaptive Exit
- Integrate clean-room `suffix_draft.c` (`p95 = 10.1 us`) AND **real lossless self-speculative loop drafting (`k=1->4` and `k=2->4`)** verified in one batched `M=2..8` `k=4` pass!
- Implement **exact hybrid state checkpoint/rollback** (NoPE KV lengths + `18.7 MiB` GDP state + Conv1D state) on draft rejection so that **accepted output is 100% BIT-EXACT `k=4` greedy (`0` mismatches vs exact `k=4` decode!)**.
- Benchmark ALL modes side-by-side on the SAME real prompts (math, code, prose — report real `tok/s`, speedup vs eager `7.95 tok/s`, mean accepted tokens/verify `E[L]`, acceptance rate `alpha`, `nvidia-smi` MiB, NVML `W`, `J/tok`, `tok/J`, and exact token match vs `k=4`):
  1. Eager Stage-1A W4A16 baseline (`k=4`, `7.95 tok/s`)
  2. Fused `sm_86` CUDA + sparse `relu^2` + CUDA Graph (`k=4` exact, `M=1`)
  3. Lossless `k=1->4` self-speculative + SuffixAutomaton (exact `k=4`, `0` mismatches!)
  4. Lossless `k=2->4` self-speculative + SuffixAutomaton (exact `k=4`, `0` mismatches!)
  5. Parameter-free `direct_margin` adaptive exit (`k_bar ~ 2.17` & `2.49`; drop falsified `KG-335G-1` 1-bit sign!)

### 4. Decisive Pre-Spend Long-Context `last_loop` vs `per_loop` Diagnostic (`KG-336B` Go/No-Go/Pivot Gate)
- Short-context `WT2-1024` showed near-zero `last_loop` vs `per_loop` gap (`8.2229` vs `8.2255`). Before spending `$1.80` Modal H200 credits on Stage-1B, test REAL `last_loop` vs `per_loop` at **`1K / 2K / 4K / 8K` context** on this RTX 3080 (`$0.00`):
  - Held-out long-context PPL (`2K`, `4K`, `8K`)
  - Needle-in-a-Haystack (NIAH) exact key retrieval across `1K, 2K, 4K, 8K` (multiple depths)
  - Multi-step reasoning / code generation token-flip & exact-answer rate (`last_loop` vs `per_loop`)
- Deliver a hard data-driven **Stage-1B (`KG-336B`) Recommendation**: should our Modal H200 `$1.80` + Nebius `$2.00` fine-tune focus on (A) `last_loop` KV repair, (B) **`k=1->4` self-distillation (boosting lossless self-spec acceptance from `87.3%` -> `>95%`!) + reasoning/code/IFBench**, or (C) BOTH?

## Deliverables & Closing Protocol
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_E2E_CRYSTALSPEC_REPORT.md`
- Write `dory2_e2e_crystalspec/FINDINGS.md` (`<= 30L`: exact verdicts, verbatim numbers, falsifiers, `file:line`)
- Write `dory2_e2e_crystalspec/DORY2_E2E_BENCH.json` + `dory2_e2e_crystalspec/SHA256SUMS` (verify `sha256sum -c SHA256SUMS` `OK`)
- Run 3-mode Python R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) on all new `.py` scripts (`0` bare `assert`s, `PYCACHE=0`).
- In your final turn, post a `<= 8L` / `<= 1,500 B` `[done]` message mentioning `@coordinator` with exact numbers + SHA-256s + verdicts, followed by `swarm_wait(since=...)` (never end with `tool_calls=[]`).
