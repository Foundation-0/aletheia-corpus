# BRIEF: `ASTRA-34-GPU` — Multi-Scale Equilibrium Router (`C+G-NL5`) + Root-Cause Fix for `B=128` Dense Parity (Targeting `6/6 PASS`)

## Context & Grounded Baseline
Your prior experiment `ASTRA-32-GPU` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra32_gpu_eq_window_nl4/`) tested `C+G-NL4` (an Equilibrium-only shift-invariant 5-word local window, `22,825` FP32 params, `0 B` core bloat) on the frozen unified `ComplexSpinor` core (`C`) across seeds `24017`, `24043`, `24089` and passed **4/6 strict gates (`G1`, `G3`, `G5` `20/20`, `G6` `4,089/4,089` mutations killed)** while reaching **`7,267/7,680` (`94.62%`, `9/10` cells `>= 90%`)**.

Only TWO narrow, cleanly diagnosed gaps separated `ASTRA-32` from a full **`6/6 PASS`**:
1. **`G2` (`4096 three` cell = `690/768 = 89.84%`, just 2 answers short of `692/768 = 90.10%`; all other 9/10 cells already passed `91.28%–97.27%`):**
   - `NL4` uses a single 5-word local window (`offsets {-2, -1, 0, +1, +2}`), which cannot span across a 3-hop nested query (`rel1 ... rel2 ... rel3 ... subject`, typically 7–11 words) in one receptive field.
2. **`G4` (12/12 serving wins, `0` copy-byte diffs, `0` action diffs, `0/7,680` online probe diffs, BUT `17/22,368` unforced dense greedy-byte diffs at `B=128` after copying ended — `11/17` identical to `ASTRA-31` and `9/315` shared rows diverging between `B=64` and `B=128`):**
   - All `17` differences occur exclusively on dense (non-copied, non-action) bytes at `B=128`, indicating batch-shape/accumulation-order sensitivity (likely BF16/cuBLAS reduced-precision reduction or GEMM tile switch between `B=64`, `B=128`, and bulk `B*T` inside the frozen `C` forward pass).

## Your Mission (Two Surgical SOP-25 Hypotheses, Zero Gate Relaxation)

### Working Directory & Resource Discipline
- Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra34_gpu_multiscale_eq_nl5/`.
- Reference (READ-ONLY — do NOT modify!) the archived scripts, checkpoints, and outputs from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra32_gpu_eq_window_nl4/` (and `astra30_gpu_contextual_router/` / `astra31_gpu_clause_gru/` as needed).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
- Acquire the heavy GPU lock cleanly via `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2400 -- ...` (or guard every GPU subprocess with `heavy_model_loader.lock`, verifying `torch.cuda.memory_allocated() == 0` and clean teardown before exit).
- **STRICTLY ZERO modification to frozen `C` weights, zero template/name-list/relation-dictionary/regex heuristics, zero bare static embeddings, zero relaxation of ANY `G1`–`G6` gate thresholds.**

### Part 1: Root-Cause Diagnosis & Exact Fix of `B=128` Dense Parity (`G4`)
Before committing to the final serving sweep, run a fast targeted diagnostic on the exact 17 logged rows from `astra32_gpu_eq_window_nl4/SERVING_DIFFERENCES.csv`:
1. Isolate **the exact operation** in frozen `C` where cached `B=128` diverges from bulk `B=128` (and where `B=64` diverges from `B=128`) on those pinned rows: check BF16 reduced-precision reduction (`torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False`), TF32 flags (`allow_tf32 = False`), `lm_head` / `out_proj` FP32 accumulation, or cuBLAS workspace determinism (`CUBLAS_WORKSPACE_CONFIG=:4096:8`).
2. Record the exact max logit delta (`max |z_online - z_bulk|`) and exact mismatch count (`out of 22,368`) for each surgical precision/determinism flag on the exact same frozen `C` weights — WITHOUT retraining `C` and WITHOUT changing `C`'s mathematical definition!
3. Choose the cleanest, lowest-overhead fix (preserving `12/12` serving wins over `A` at `B=8, 32, 64, 128` on throughput, peak VRAM, and NVML `tok/J`!) that drives full online-vs-bulk parity to **`0/22,368` greedy-byte diffs, `0` copy-byte diffs, `0` action diffs** (and verify cross-batch stability `B=64` vs `B=128`). If a flag also fixes `A` or applies symmetrically to both `A` and `C`/`NL5`, apply it identically across `A`, `C`, and `NL5` for a 100% fair benchmark!

### Part 2: `C+G-NL5` — Multi-Scale Equilibrium-Only Shift-Invariant Router (`<= 25,000` FP32 params)
Design and test **`C+G-NL5`** on the EXACT same frozen `C` weights, same `3` seeds (`24017`, `24043`, `24089`), same training generator (`4,096` examples/seed, `1,024` draws of `128` clauses, no held-out leakage), and same `7,680`-item held-out unseen-entity benchmark (`10` cells: `T in {2048, 4096}` x `{one, two, three, overwrite, passive}`):
- Keep the replicated **Equilibrium-only Galilean-detrended feature path** (ZERO static bare embeddings, ZERO recurrent router state, `0 B` core bloat).
- Expand shift-invariant clause receptive field cleanly within the **`<= 25,000` FP32 parameter budget** so a single forward pass spans 3-hop nested queries (`7–11` words) without losing local sharpness or adding CUDA-graph overhead:
  - Candidate A (**Multi-Scale Dilated Equilibrium Window `NL5-dil`**): e.g. shared `256 -> d_w` (`d_w=20` or `24`) bias-free projection + L2 norm, feeding a **7-offset dilated window `{-4, -2, -1, 0, +1, +2, +4}`** (covers 9 words in 1 parallel layer!) into `MLP(7*d_w -> H -> 6)`, OR
  - Candidate B (**2-Layer Shift-Invariant Depthwise/Pointwise Local Conv `NL5-conv2`**): e.g. `256 -> 24` + L2 norm -> `k=5` local context layer (`120 -> 64`) -> residual `k=5` (or `k=3` dilated `d=2`) refinement (`RF=9` words) -> `6` tags, all `< 25,000` params!
- Run a clean **development/ablation comparison** (strictly on held-out dev split OR matched controls — NEVER tune hyperparameters on the `7,680` final test split! Use the same preregistered training protocol and include matched controls `NL4` [5-word local `{-2..+2}`], `NL5` [multi-scale `RF=9`], `NL5 + bare` [confirming the bare-embedding removal law still holds!], and `NL5-narrow` [3-word `{-1,0,+1}`] in **G5**!).
- Keep **G1** (fresh `8,192`-byte training `C-selckpt` vs `A`, `3/3` strict wins + `0.0` loss parity), **G2** (all `10/10` cells `>= 90.0%` on `7,680` unseen entities, `0/768` for `A` and bare `C`), **G3** (WikiText-2 `64 x 8,192` NLL beats `A`, within `0.005` of `C`, `0` overrides, `768/768` phases), **G4** (CUDA-graph serving `12/12` strict wins at `B=8, 32, 64, 128` with real NVML `tok/J` + `0/22,368` online/bulk parity diffs + `0` online probe diffs), **G5** (full matched ablation table proving multi-scale RF + Equilibrium-only superiority), and **G6** (exhaustive mutation suite killing `100%` of mutations, `0` survivors, `3x R4` byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, `SHA256SUMS` clean).

## Required Outputs in Working Directory
1. `ASTRA34_GPU_REPORT.md` — Concise, exact, publication-grade report with:
   - Headline verdict table (`G1`–`G6` PASS/FAIL + exact numbers)
   - Root-cause diagnosis table of the `B=128` dense parity diffs (`ASTRA-32` -> `ASTRA-34` fix, exact op, max logit delta, mismatch count before/after)
   - Full `10`-cell held-out table (`A`, `C`, `NL4`, `NL5`, controls) with exact counts `/768` and percentages
   - `G1`, `G3`, `G4` (with real NVML `Mean W`, `Wh`, `tok/J` and `B=1, 8, 32, 64, 128`), `G5` ablation table, and `G6` mutation/R4 table
   - Honest disclosure of any remaining failure or trade-off (never hide or rationalize a failing gate!).
2. Self-contained reproducible verification + mutation scripts (`verify_astra34_gpu.py`, `mutate_astra34_gpu.py`), CSV/JSON telemetry artifacts, and `SHA256SUMS`.
3. Clean GPU teardown (`nvidia-smi` `< 50 MiB` free/idle before exit) and ZERO large weights copied unnecessarily (reference frozen `C` checkpoints by relative/archived read-only path or keep `WEIGHTS` strictly out of any git repo).
