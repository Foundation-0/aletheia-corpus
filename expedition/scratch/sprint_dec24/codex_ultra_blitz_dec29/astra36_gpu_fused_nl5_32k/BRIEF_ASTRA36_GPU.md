# BRIEF: `ASTRA-36-GPU` — Fused GPU Kernel for `C+G-NL5` (`15/15` Serving Wins Including `B=1`) + `16K–32K` & Spurious-Write Stress Test

## Context & Grounded Baseline
`ASTRA-34-GPU` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra34_gpu_multiscale_eq_nl5/`) passed **`6/6` strict gates** with `C+G-NL5` (`19,689` FP32 params, `0 B` added to frozen `2,240,256`-param `ComplexSpinor` `C`):
- **`G2`**: `7,573/7,680` (`98.61%`) on archived `4096/8192` prompts & `7,581/7,680` (`98.71%`) on `2048/4096`, `10/10` cells PASS, `360/360` exact causal cuts.
- **`G3`**: `0` overridden bytes across `1,572,864` WikiText-2 test positions, `768/768` exact phases.
- **`G4`**: `12/12` serving wins at `B in {8, 32, 64, 128}` (`B=128`: `96,306 tok/s`, `111.7 MiB`, `1,677.7 tok/J` vs `A`'s `5,917 tok/s`, `4,132.3 MiB`, `75.5 tok/J`), **`0/22,368` online-vs-bulk parity diffs**, `0/315` cross-batch diffs.
- **`G6`**: `118,627/118,627` mutations killed, `3x R4` byte-identical.

Two genuine engineering & scientific frontiers remain cleanly open in `ASTRA34_GPU_REPORT.md`:
1. **`B=1` serving overhead (`1,473.1 tok/s`, `48.09 tok/J` vs `A`'s `2,611.9 tok/s`, `66.51 tok/J` and `C`'s `3,902.1 tok/s`, `93.18 tok/J`):**
   - Because `C+G-NL5`'s online router + 32-slot graph state ran as un-fused PyTorch micro-ops inside the CUDA graph on every byte (`+400 µs` overhead per step on a `256 µs` `C` step), `C+G-NL5` trailed `A` at `B=1` (`0/3 descriptive`).
   - Yet on ~95% of bytes (non-terminators), the router ONLY updates an 8-byte ring mean, a 7-letter weighted word accumulator, and an active copy cursor — and ONLY executes the `19,689`-param 2-layer contrast MLP + 32-slot table lookup at clause terminators (`. ! ? \n`)!
2. **Spurious writes & `16K–32K` long-horizon / 4-hop scaling:**
   - On `1,572,864` WikiText-2 test positions, `NL5` recorded `664` spurious writes (safe with `0` overrides on WikiText-2, but risky at `16K–32K` context lengths where dense WikiText-2 filler between gold facts and queries could trigger FIFO eviction in the 32-slot table!).

## Your Mission (Two Concrete, Falsifiable Strikes — Zero Frozen-Core Weight Changes)

### Working Directory & Resource Discipline
- Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra36_gpu_fused_nl5_32k/`.
- Reference (READ-ONLY — do NOT modify!) frozen `C` checkpoints and archived scripts/prompts from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra34_gpu_multiscale_eq_nl5/` (and `astra32_gpu_eq_window_nl4/` as needed).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
- Guard GPU runs cleanly via `heavy_model_loader.lock` / `host_resource_guard.py --min-mem-gib 10 --require-gpu-idle`, verify `torch.cuda.memory_allocated() == 0` and clean GPU teardown (`< 50 MiB`) before exit.
- **ZERO modification to frozen `C` weights, ZERO relaxation of any `ASTRA-34` gate, ZERO template/name-list/regex heuristics in inference, ZERO WikiText-2 validation/test leakage into training.**

---

### Strike 1: Fused GPU Kernel (`Triton` or Custom CUDA/C++ Extension) for `C+G-NL5` Targeting **`15/15` Strict Serving Wins (`B = 1, 8, 32, 64, 128`)**
1. Inspect `astra34_gpu_multiscale_eq_nl5/decode.py` (and related online-step files) to profile the exact per-op overhead of `C+G-NL5` vs bare `C` at `B=1` and `B=128`.
2. Implement a **fused GPU kernel** (custom CUDA extension via `torch.utils.cpp_extension.load` / `nvcc`, or `triton.jit`, whichever gives the lowest launch latency inside a single captured CUDA graph with **ZERO CPU-GPU syncs**!) for the online `C+G-NL5` step:
   - Fuse the Galilean 8-byte ring-mean update + ASCII word boundary / 7-letter weighted accumulator (`3,1,1,1,1,1,1`) + terminator-predicated execution of the `19,689`-param 2-layer contrast router + 32-slot table write/multi-hop query traversal + copy-cursor logit override into **1–2 ultra-lean CUDA kernels** inside the captured CUDA graph (while preserving the EXACT symmetric `allow_bf16_reduced_precision_reduction = False` + `B=128` 64-row QKV tiling serving policy from `ASTRA-34`!).
   - Also check whether the `C` single-step scan/FFN can be kept 100% mathematically identical while eliminating avoidable Python/PyTorch dispatch overhead inside the CUDA graph (`A` and `C` must remain completely fair, unmodified baselines under the identical CUDA graph capture & serving policy!).
3. **Exact Equivalence & Serving Gate (`G4-Fused`):**
   - Verify **BIT-FOR-BIT / EXACT DECISION PARITY** between the fused GPU kernel and the reference `ASTRA-34` bulk/online paths across all 3 seeds (`24017`, `24043`, `24089`) and all 5 batch sizes `B in {1, 8, 32, 64, 128}`: **`0/22,368` greedy-byte diffs, `0` copy-byte diffs, `0` action diffs, `0/7,680` probe diffs, `0/315` cross-batch diffs**!
   - Benchmark **`B in {1, 8, 32, 64, 128}`** (`>= 1.0s` synchronized replay per cell, real NVML trapezoid energy integration `Mean W`, `Wh`, `tok/J`, peak VRAM) for **`A`**, **`C`**, **`C+G-NL5 (unfused)`**, and **`C+G-NL5 (fused)`**.
   - **Target:** Strict `3/3` seed wins of **`C+G-NL5 (fused)` over `A` at EVERY batch size `B = 1, 8, 32, 64, 128` (`15/15` strict wins: higher `tok/s`, lower `Peak MiB`, higher NVML `tok/J`!)** AND report exact overhead vs bare `C` (`µs/step`) and exact speedup vs `ASTRA-34` unfused `NL5`!

---

### Strike 2: `16K–32K` Long-Horizon + `4`-Hop Stress Test & WikiText-2 Spurious-Write Suppression (`NL5-cal`)
1. **First stress-test the EXACT unchanged `ASTRA-34` `NL5` weights (0 retraining)** on a clean held-out long-horizon benchmark across all 3 seeds (`24017`, `24043`, `24089`, new unseen entity names & WikiText-2 **test-split** filler):
   - Context lengths **`T = 16,384`** and **`T = 32,768`** bytes (note: check `A`'s OOM boundary honestly if `A` cannot fit `32K` in 8 GB VRAM — record exact OOM or latency/VRAM for `A`, `C`, and `C+G-NL5`!).
   - Tasks: `one`, `two`, `three`, **`four` (4-hop nested query — verify graph traversal supports `k >= 4` hops cleanly!)**, `overwrite`, `passive`.
   - Measure exact accuracy, exact spurious-write count during WikiText-2 filler, and exact FIFO eviction failures caused by spurious writes!
2. **Negative-Clause Spurious-Write Calibration (`NL5-cal`):**
   - Using the **EXACT same `19,689`-parameter `NL5` architecture** (`0 B` added to `C`), refit across all 3 seeds with an added negative-clause stream drawn **strictly from the WikiText-2 TRAINING split** (NEVER validation or test split — verify disjoint SHA-256 hash separation in code and report!) labeled `no_action` / `other`.
   - Compare **`NL5` (uncalibrated)** vs **`NL5-cal`** head-to-head on:
     1. **WikiText-2 test split (`G3`, `1,572,864` positions):** spurious writes (`664 -> ?`), spurious queries (`61 -> ?`), `0` overridden bytes, `0.000000000` NLL delta vs `C`, `768/768` exact phases.
     2. **Archived `4,096/8,192` benchmark (`G2`, `7,680` prompts, SHA-256 `21ff3697...`):** must remain **`10/10` cells PASS (`>= 90%`, ideally `>= 98%`)** and `0` off-gold degradation (report exact off-gold write reduction from `12,654 -> ?`!).
     3. **New `16,384` & `32,768` long-horizon + `4`-hop benchmark:** quantify exact accuracy gain from eliminating spurious-write FIFO evictions!
     4. **Fused CUDA serving (`G4-Fused`)** on `NL5-cal` (same `19,689` params -> identical fused kernel speed & `0/22,368` parity!).
3. **Exhaustive Audit (`G6`):**
   - Build self-contained `verify_astra36_gpu.py` and `mutate_astra36_gpu.py` (0 bare `assert`s, `100%` mutation kill rate, `0` survivors, `3x R4` byte-identical stdout & empty stderr across `-I -B`, `-I -O -B`, `-I -B -W error`) and seal `SHA256SUMS`.

## Required Deliverables in Working Directory
1. `ASTRA36_GPU_REPORT.md` — Concise, honest, publication-grade report with:
   - Headline verdict table (`G1`–`G6` + `G4-Fused 15/15` + `16K/32K` + `NL5-cal` spurious-write table)
   - Exact `B=1, 8, 32, 64, 128` serving comparison (`A`, `C`, `NL5-unfused`, `NL5-fused`: `tok/s`, `Peak MiB`, `Mean W`, `Wh`, `tok/J`, added `µs/step`, `Wins vs A`) + exact `0/22,368` parity verification
   - `16K` and `32K` long-horizon + `4`-hop results (`NL5` vs `NL5-cal`, plus exact spurious-write & FIFO-eviction counts)
   - WikiText-2 test-split spurious-write comparison (`664 -> ?`, disjoint train/val/test split hashes) + archived `4096/8192` `7,680`-prompt retention check
   - `G6` mutation + `3x R4` table and honest limitations/trade-offs.
2. Clean fused kernel source (`*.cu` / `*.py`), `verify_astra36_gpu.py`, `mutate_astra36_gpu.py`, compact CSV/JSON/SVG telemetry, and `SHA256SUMS`.
3. Verify clean GPU teardown (`nvidia-smi < 50 MiB`) before exit.
