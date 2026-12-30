# ASTRA-38-GPU: Fair Pre-Cast BF16 Fused `C+G-NL5`, Controlled Single-Factor Pareto Calibration (`NL5-cal2`), and `64K` Continuous Multi-Hop Streaming

## Context & Starting Assets (Read-Only Reference)
- Prior fused CUDA kernel study: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra36_gpu_fused_nl5_32k/`
  - Contains `nl5.cu` (single 256-thread/sequence fused CUDA kernel), `fused.py`, `decode.py`, `online.py`, `calibration.py`, `precast.py`, `serving.py`, `streaming.py`, `ASTRA36_GPU_REPORT.md`, and archived frozen `ComplexSpinor` (`C`, `2.24M`) + `Attention` (`A`) + `NL5` weights/artifacts.
  - Also see `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra34_gpu_multiscale_eq/` for original archived `2048/4096` and `4096/8192` prompt sets and baselines if referenced by `astra36`.
- Working directory (write ALL new code, results, and report here — NEVER modify `astra34` or `astra36` files!):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra38_gpu_precast_pareto_64k/`
- Final expected report:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra38_gpu_precast_pareto_64k/ASTRA38_GPU_REPORT.md`

## Hardware, Environment & Strict Host Safety Rules
- GPU: Single NVIDIA RTX 3080 Laptop (`8 GiB` VRAM, SM_86). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `HF_HUB_OFFLINE=1`).
- **CRITICAL**: Wrap EVERY GPU subprocess with `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds <N> -- ...` (or follow `astra36`'s `guard.sh` pattern cleanly, releasing GPU completely between subprocesses!).
- Keep peak VRAM safely below `7,200 MiB` (watch `Attention A` at `32K`/`64K` carefully — measure exact `A` peak VRAM and handle OOM cleanly via explicit try/except + `torch.cuda.empty_cache()` rather than crashing the host!).
- Every GPU subprocess MUST end with `torch.cuda.memory_allocated() == 0` and post-process `nvidia-smi` `<= 5 MiB`.
- **ZERO** cheating: zero hardcoded entity/relation lists, zero lexical templates/regexes, zero gold offsets, zero `test`-split leakage during calibration or model selection!

## Scientific Motivation & Three Preregistered Objectives

`ASTRA-36-GPU` achieved two major breakthroughs and uncovered two sharp open questions:
1. Fusing `NL5` into one CUDA kernel (`nl5.cu`) achieved **`15/15` strict serving wins (`B = 1, 8, 32, 64, 128`)** (`3,905.9 tok/s` at `B=1` / `+7.27 us` vs bare `C`; `317,083.1 tok/s` at `B=128` / `53.36x` vs `A`), and a diagnostic showed **pre-casting frozen affine operands to BF16 (`4.34 MB`)** cut `B=1` median GPU step time further from `246.2 us` to `183.8 us` (`~5,440 tok/s`) and `B=128` from `384.6 us` to `312.1 us` (`~410K tok/s`) with byte-identical outputs.
2. Exploratory `NL5-cal` slashed WikiText-2 test spurious writes **`664 -> 1`** and eliminated all **`106/106` `32K` FIFO evictions** (`16K` `94.88% -> 96.79%`, `32K` `91.84% -> 95.83%`, 4-hop `96.88%`), **BUT**:
   - It bundled two recipe changes (ordinary train sentences + title-case name diversification), preventing attribution.
   - It missed the `692/768` per-cell floor on `8K passive` by just 2 answers (`690/768`), leaving `4K/8K` at `9/10` instead of `10/10`.
   - Its `O(1)`-VRAM streaming had not yet been pushed to **`64K` (`65,536` continuous bytes)**!

**Lock a SHA-256 Preregistration (`PREREGISTRATION.json` + `PREREGISTRATION.sha256`) BEFORE running any GPU experiment** defining all protocols, hyperparameter grids, validation selection criteria, and kill gates:

### Objective 1 — Fair Pre-Cast BF16 Serving Arena (`B = 1, 8, 32, 64, 128`, Apples-to-Apples)
1. Implement **symmetric pre-cast BF16 frozen-weight caching** for ALL THREE architectures:
   - `A-precast` (Dense Attention `A` with pre-cast BF16 frozen affine weights),
   - `C-precast` (bare `ComplexSpinor` `C` with pre-cast BF16 frozen affine weights),
   - `NL5-precast` (fused `nl5.cu` `C+G-NL5` with pre-cast BF16 frozen affine weights — plus `NL5-cal2-precast` once locked in Objective 2!).
2. Also include un-precast `A` and `NL5` (or verify against `ASTRA-36` baselines) so the gain from pre-casting is cleanly isolated for BOTH `A` and `C+G-NL5`.
3. Enforce exact parity (`allow_bf16_reduced_precision_reduction=False`, 64-row QKV tiling at `B=128` as needed): prove **0/22,368 greedy/copy/action parity diffs**, **0/699 span diffs**, **0/7,680 probe diffs**, **0/315 cross-batch diffs**, and **0 diffs between standard and pre-cast outputs**!
4. Benchmark across ALL FIVE batch sizes `B in {1, 8, 32, 64, 128}` with NVML power integration (`nvml_avg_power_w`, `tok/s`, `tok/J`, `J/tok`, peak VRAM `MiB`, step latency `us`, overhead `us` vs `C-precast`, and CUPTI device op counts).
   - **Kill Gate G1 (Fair Pre-Cast Serving):** `NL5-precast` must beat BOTH `A` AND `A-precast` on ALL `15/15` cells (`3` metrics × `5` batch sizes: `tok/s`, peak VRAM, `tok/J`), with honest reporting of `A-precast`'s speedup too!

### Objective 2 — Controlled Single-Factor Isolation & Pareto Calibration (`NL5-cal2`, ZERO Test Peeking)
1. **Strict Split Hygiene (Verify SHA-256 Pins):**
   - Training updates use **WikiText-2 `train` split ONLY** (`2e07fe93...`) + synthetic training episodes (fresh seeds disjoint from evaluation).
   - Model selection (choosing the single locked `NL5-cal2` operating point) uses **ONLY WikiText-2 `validation` split (`93abc2e0...`) + held-out synthetic `validation` episodes** (explicitly including `passive`-voice episodes at `4K/8K` and multi-hop episodes!).
   - **NEVER** inspect WikiText-2 `test` (`430983e5...`) or the archived `2048/4096`/`4096/8192` evaluation prompt sets during sweep/selection! Only evaluate the SINGLE locked winner (plus ablations for scientific attribution AFTER locking the winner!) on held-out test/archived grids.
2. **Controlled `2 × 3` Factorial Design (Exact Attribution):**
   - **Factor A (Negative-Clause Calibration Weight `λ_neg` on ordinary WikiText-2 `train` sentences, ZERO name diversification):** sweep e.g. `λ_neg in {0.15, 0.35, 0.70}` (or negative-batch ratio `{8, 16, 32}` out of `96` positive — keeping passive-voice positive clauses balanced/upweighted in training if needed so passive syntax isn't collateral damage!).
   - **Factor B (Title-Case Name Diversification):** `OFF` vs `ON` at matched `λ_neg`.
   - This isolates exactly how much of the spurious-write drop and `8K passive` trade-off came from ordinary-sentence negatives vs name diversification!
3. **Lock ONE Preregistered Winner `NL5-cal2` purely from `val`:**
   - Selection rule (preregistered): among candidates passing `val` passive-voice accuracy `>= 96%` (leaving safe margin above the `692/768 = 90.10%` floor!) and `val` multi-hop accuracy `>= 97%`, pick the candidate with the **lowest WikiText-2 `val` spurious write rate**.
4. **Final Single-Shot Held-Out Evaluation of Locked `NL5-cal2` (and original `NL5`):**
   - Archived `2048/4096` & `4096/8192` prompt grids (`10/10` cells `>= 692/768` on BOTH grids, including `8K passive`!).
   - Held-out WikiText-2 `test` split (`0` overrides on `768/768` phases, spurious write count vs `664` baseline, spurious query count vs `61`, off-gold writes vs `12,654`).
   - `360/360` distinct causal cuts, `22/22` G5 ablations, `0` parity diffs (`online` vs `bulk`, `fused` vs `unfused`, `precast` vs `fp32`, cross-batch `B=1..128`).
   - **Honesty Rule:** If the locked `val`-selected `NL5-cal2` still misses any cell floor on `2K/4K` or `4K/8K`, DO NOT retune on test — report the exact Pareto trade-off honestly and keep original `NL5` as gate-qualified alongside the clean attribution table!

### Objective 3 — First-Ever `64K` (`65,536`-Byte) Continuous Multi-Hop Streaming Stress Test
1. Extend `ASTRA-36`'s long-horizon streaming benchmark cleanly to **`16,384`, `32,768`, AND `65,536` (`64K`) continuous bytes** (`1, 2, 3, 4` hops + overwrite + passive distractors, 3 seeds, disjoint evaluation seeds, `0` core state reset).
2. Evaluate ALL relevant arms:
   - `NL5` (original fused, pre-cast BF16)
   - `NL5-cal2` (locked val-selected fused, pre-cast BF16)
   - `C-precast` (bare `ComplexSpinor` `C`)
   - `A-precast` (dense Attention `A`: run at `16K`, `32K`, and attempt `64K` under guarded VRAM cap — record exact peak VRAM and wall time, or exact OOM/context-limit failure honestly if `A` exceeds `8 GiB` VRAM at `64K`!)
3. Record for every horizon (`16K`, `32K`, `64K`):
   - Pooled & per-hop (`1..4` hop) & passive accuracy (`exact hits / total`),
   - Total FIFO evictions and FIFO-caused misses,
   - `B=1` end-to-end prefill+decode wall time (`ms`), throughput (`tok/s`), and peak VRAM (`MiB`), showing `C+G-NL5`'s flat `O(1)` memory curve vs `A`'s quadratic growth!
   - Exact online-vs-bulk / fused-vs-unfused streaming decision parity (`0` diffs across all `64K` byte positions!).

### Objective 4 — Self-Contained Verification, Mutation Audit, Publication SVG & Clean Report
1. Generate a clean, publication-grade SVG chart (`SERVING_AND_64K_SCALING.svg`) showing:
   - Panel A: Serving throughput (`tok/s`) & energy (`tok/J`) across `B=1..128` for `A`, `A-precast`, `NL5-unfused`, `NL5-fused`, and `NL5-precast` (`NL5-cal2`).
   - Panel B: `2K -> 64K` long-horizon accuracy & peak VRAM scaling (`O(1)` `NL5` vs `A`).
2. Write stdlib-only, zero-bare-`assert` CPU audit tools:
   - `verify_astra38_gpu.py` (3x R4 byte-identical, `0` stderr)
   - `mutate_astra38_gpu.py` (`100%` mutation kill rate, `0` survivors, 3x R4 byte-identical, `0` stderr)
3. Seal all artifacts with `SHA256SUMS` (`sha256sum -c SHA256SUMS` OK).
4. Write `ASTRA38_GPU_REPORT.md` with complete, exact, unspun tables, split provenance hashes, honest limitations, worker teardown table (`<= 5 MiB`, `0` live allocations), and 3x R4 digests.
