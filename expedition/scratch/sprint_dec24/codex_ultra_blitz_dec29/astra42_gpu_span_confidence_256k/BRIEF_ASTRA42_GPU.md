# ASTRA-42-GPU — Pre-Argmax Continuous Span Confidence & Backbone-Frozen Continuous Event Gate through 256K

## Context & Scientific Problem (Direct SOP-25 Inversion of ASTRA-40-GPU)

Our prior RTX 3080 study (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra40_gpu_priority_eviction_128k/`, paired with frozen checkpoints and archive at `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra38_gpu_precast_pareto_64k/`) established two decisive facts on the 2,240,256-parameter pre-cast BF16 ComplexSpinor backbone + 19,689-parameter FP32 NL5 associative reader:

1. **`FIFO-128` matched unlimited replay through `128K`** (`16K: 95.31%`, `32K: 95.31%`, `64K: 95.40%`, `128K: 95.57%`, `1,101/1,152`) at flat `64.95 MiB` allocator footprint and `52.8x` CUDA-graph serving speedup / `76.7x` tok/J over FlashAttention `A-precast` at `B=128` — **ONLY because max distinct detected keys stayed `37–76 <= 128` (zero evictions)!** At `256K`, spurious prose writes (`53,678` at `128K`, scaling linearly with stream length) will push distinct detected keys above `128` and trigger the exact same FIFO cliff unless spurious prose writes are separated or suppressed!
2. **`MINMARG-32` failed the 90% recovery gate** (`58.07%` at `64K`, `19.88%` at `128K`; `mentor` retention collapsed to `0.96%` while `friend` kept `95.76%`) **for one exact structural reason:** `nl5/event` is a `9 -> 32 -> 3` MLP whose input vector consists purely of discrete hard role counts + one-hot terminator flags (`margin.py`). Hard argmax discretization BEFORE `nl5/event` erases ALL continuous token-level uncertainty, collapsing every period-ended write to just **3 discrete relation constants per seed**!

**THE CORE SCIENTIFIC QUESTION OF `ASTRA-42-GPU`:**
Inside the **EXACT SAME FROZEN `19,689`-parameter `nl5` head** (`nl5/{W_mem, local, refine, pointer, event}`), the token-level role/pointer tagger **`nl5/pointer`** ALREADY produces **continuous per-byte logits** BEFORE hard argmax!

Does restoring **continuous pre-argmax pointer-span information** — first with **ZERO retraining (`Track 1`)**, and second via a **backbone-frozen continuous-feature event-gate micro-head (`Track 2`, keeping all `2,240,256` ComplexSpinor backbone weights AND `nl5/{W_mem, local, refine, pointer}` `100%` frozen!)** — break the 3-value degeneracy, slash spurious prose writes, and hold **`>= 90%` (targeting `~95%`!) exact multi-hop retrieval all the way through `128K` and `256K` inside a hard `32`-slot (`<= 640 B`/seq) table** while preserving zero archive regression and `15/15` CUDA-graph serving dominance?!

---

## Mandatory Two-Track Experimental Design (Strict Preregistration & Zero Test Leakage)

Work directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra42_gpu_span_confidence_256k/`
Reference pinned inputs (read-only; verify SHA-256 against `astra38_gpu_precast_pareto_64k/SHA256SUMS` and `astra40_gpu_priority_eviction_128k/SHA256SUMS`):
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra38_gpu_precast_pareto_64k/inputs/` (3 paired seeds: `24017, 24043, 24089`)
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra40_gpu_priority_eviction_128k/` (existing fused CUDA reader, prompt generators, archive grids, `FIFO-32`/`FIFO-128` baselines)

**PREREGISTER FIRST (`PREREGISTRATION.json` + `PREREGISTRATION.sha256`) BEFORE OPENING ANY TEST STREAM (`16K / 32K / 64K / 128K / 256K`)!**

### Track 1: Zero-Retraining Pre-Argmax Continuous Pointer-Span Confidence (`SPANCONF-32`, `TAU-SPANCONF-32`, `SPANCONF-128`)

1. **Zero parameter edits, zero gradients, zero retraining.** Keep ALL `2,240,256` BF16-precast backbone weights AND ALL `19,689` FP32 `nl5` weights bit-for-bit identical to the locked checkpoints.
2. **Upstream Continuous Score Extraction (inside fused CUDA reader + exact CPU reference):**
   - At every emitted write, BEFORE hard argmax discards uncertainty, inspect the continuous `nl5/pointer` logits across the detected `{SRC, REL, DST}` span bytes (and optionally the backbone's continuous token log-prob / entropy at the span if cheap inside the single fused block — keep exact extra bytes/seq and registers documented!).
   - Define a small, clean, preregistered family of `<= 6` candidate continuous span-confidence functionals (e.g., `S1`: minimum pointer logit margin `z_(1) - z_(2)` across all tagged `{SRC, REL, DST}` bytes; `S2`: mean pointer logit margin across `{SRC, REL, DST}` bytes; `S3`: minimum of `(mean_src_margin, mean_rel_margin, mean_dst_margin)`; `S4`: minimum pointer softmax log-probability across `{SRC, REL, DST}`; `S5`: joint `min_role_margin` minus span-irregularity / non-tag gap penalty; `S6`: `S1` + backbone surprise if cleanly available without slowing decode).
   - **Validation-Only Selection (`LOCK.json`):** Evaluate all candidates strictly on the **validation split** (including held-out validation prose distractors — ZERO test prompts touched!). Measure:
     - Exact continuous support cardinality (confirm the 3-value degeneracy is truly broken!).
     - Validation AUROC & precision-recall separating genuine fact writes vs spurious prose writes, plus extreme-value tail crossover (`max prose score > min exact-fact score`).
     - Select and **LOCK** (with SHA-256 receipt `LOCK.json`) ONE winning zero-retraining continuous score (`SPANCONF`) and ONE optional admission threshold (`TAU-SPANCONF`) that preserves `100%` (or preregistered `>= 99.5%`) of validation exact facts while maximally rejecting validation prose writes.

### Track 2: Backbone-Frozen Continuous-Feature Event-Gate Micro-Head (`CONTGATE-32`, `CONTGATE-128`)

1. **Architectural Bottleneck Surgery (ONLY `nl5/event` upgraded; `99.9%+` of network FROZEN!):**
   - Freeze `100%` of the `2,240,256`-parameter ComplexSpinor backbone AND freeze `100%` of `nl5/{W_mem, local, refine, pointer}` (exact SHA-256 checksum verified before and after!).
   - Replace ONLY the `9 -> 32 -> 3` hard-count `nl5/event` MLP (323 params) with a compact **Continuous-Feature Event Gate** (`~1K–4K` FP32 params, single small MLP inside the SAME fused 256-thread CUDA block!) that consumes:
     - The original 9 discrete features (`has_src, has_dst, rel_onehot[3], term_onehot[4]`), **PLUS**
     - Continuous pre-argmax span-confidence summaries extracted from the frozen `nl5/pointer` logits over the candidate clause (`SRC/REL/DST` min/mean/std margins, span byte lengths, fraction of unassigned/ambiguous bytes in the clause, inter-span gap lengths, clause byte length, and optionally frozen `refine` norm/summary — zero access to prompt labels or lookahead!).
   - **Strict Zero-Leakage Training / Calibration (Validation/Train Splits ONLY, per seed `24017, 24043, 24089`):**
     - Train ONLY the tiny `~1K–4K`-param continuous event gate on **strictly disjoint training/validation prose + fact streams** (NEVER touching any test prompt, test seed-stream, or test length `16K–256K`, and strictly excluding all test-entity vocab/templates if disjoint splits exist — document exact train/val vs test disjointness in `PREREGISTRATION.json` and verify hash disjointness!).
     - Use a clean, reproducible deterministic PyTorch training recipe (fixed seed, fixed epoch/step budget, validation early-stopping + operating-point threshold lock in `LOCK.json` BEFORE `TEST_OPEN.json`!).
   - **Fused CUDA Kernel Implementation:** Compile the continuous-feature event gate cleanly into the SAME single-block 256-thread fused CUDA reader (`nl5_spanconf.cu`) with exact zero-discrete-diff parity against independent PyTorch + Python CPU replay!

### Long-Context Streaming Ladder (`16K / 32K / 64K / 128K / 256K`) + Honest Kill Gates

1. **Test Lengths:** `16K, 32K, 64K, 128K`, AND **`256K`** (pushing past `FIFO-128`'s `76`-key ceiling so we explicitly test whether `FIFO-128` finally hits the eviction cliff at `256K`! Verify exact memory safety at `256K`: remember ComplexSpinor + reader is `O(1)` VRAM `~65 MiB` at `256K`! For `A-precast`, do NOT OOM at `256K` — only time `A-precast` if conservative workspace formula fits safely under `5.5 GiB`, otherwise report exact analytical KV-cache size `4,096 * B * (T+7)` bytes = `1,073.8 MiB` at `B=1` and skip OOMing!).
   - Keep `1,152` prompts/length at `16K–128K` (exact continuity with `ASTRA-40-GPU`!) and at `256K` use either all `1,152` prompts or a preregistered paired subset (e.g., `576` or `1,152` prompts — check exact wall-clock budget first so total run finishes comfortably inside `<= 38 min`!).
2. **Arms to Compare Side-by-Side:**
   - `FIFO-32` (frozen baseline — reproduces `ASTRA-40-GPU` exactly!)
   - `FIFO-128` (frozen 128-slot baseline — tests whether `256K` breaks `FIFO-128`!)
   - `SPANCONF-32` and `TAU-SPANCONF-32` (Track 1 zero-retraining continuous pointer-span priority/admission)
   - `SPANCONF-128` (Track 1 128-slot — tests `256K` overflow if `FIFO-128` overflows!)
   - `CONTGATE-32` (and `CONTGATE-128` if `CONTGATE-32` ever overflows) — Track 2 backbone-frozen continuous event gate in just `32` slots (`<= 640 B`/seq!)
   - `Unlimited NL5 replay` (oracle ceiling for Track 1) and `Unlimited CONTGATE replay` (oracle ceiling for Track 2)
3. **Preregistered Quantitative Gates (Honest Pass/Fail — Zero Goalpost Shifting!):**
   - **G1 (3-Value Degeneracy Broken):** Unique continuous score count `>> 3` per seed; report exact AUROC & extreme-value tail crossover (`max prose > min fact`) for both `SPANCONF` and `CONTGATE`.
   - **G2 (32-Slot Cliff Smashed):** Does `SPANCONF-32` (zero-retraining) or `CONTGATE-32` (backbone-frozen micro-gate) achieve **`>= 90.0%` exact multi-hop retrieval at `64K` AND `128K` AND `256K` inside `32` slots (`<= 640 B`/seq)**?!
   - **G3 (Prose False-Write Suppression):** Exact count of spurious prose writes emitted & admitted at `64K / 128K / 256K` (report exact suppression factor vs `53,678` at `128K` and `256K` baseline!).
   - **G4 (Zero Archive Regression & Suffix Causality):** Re-verify ALL new arms on archived `2K-4K` (`7,680`) and `4K-8K` (`7,680`) grids (`G2`, `G5`, exact suffix causality cuts — flag any regression honestly!).
   - **G5 (Adversarial Stress Tests):** Lower-margin overwrite, synthetic `40`/`48`-distinct-key genuine overflow, and **adversarial near-fact prose distractors** (sentences mimicking valid entity/relation syntax without genuine facts — tests whether `CONTGATE-32` overfit simple prose vs genuine syntactic structure!).
   - **G6 (CUDA-Graph Serving & NVML Efficiency, `B = 1, 8, 32, 64, 128`):** Simultaneous strict wins (`15/15` seed-batch and `5/5` pooled) against `A-precast` on `tok/s`, `tok/J` (real NVML integrated board joules with explicit disclaimer), and peak VRAM, plus CUPTI device ops and latency delta vs `FIFO-32`!
   - **G7 (Parity & Teardown):** `0` discrete diffs across CUDA-graph vs PyTorch + Python CPU replay; `0` diffs across full long-context table replay; every GPU worker wrapped with `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `0.73` allocator fraction, explicit `torch.cuda.memory_allocated() == 0` and fresh `nvidia-smi <= 5 MiB` post-exit!

---

## Mandatory CPU Verification, 3x R4 Parity, Mutations, & Deliverables

1. Write standalone pure-stdlib CPU verifier (`verify_astra42_gpu.py`) and mutation harness (`mutate_astra42_gpu.py`, `>= 100` semantic + CSV + manifest mutations, `100%` kill rate, `0` survivors, zero bare `assert`s verified via `ast`).
2. Run **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`) on BOTH CPU scripts: exit `0`, `0` stderr bytes, byte-identical stdout, sealed in `R4.json` and `SHA256SUMS` (`sha256sum -c` `100%` OK).
3. Render a clear publication-grade SVG summary figure (`SPAN_CONFIDENCE_256K.svg`) showing: (a) `16K -> 256K` exact retrieval curves for `FIFO-32`, `FIFO-128`, `SPANCONF-32`, `CONTGATE-32`, and unlimited replay; (b) continuous fact-vs-prose score distributions (`SPANCONF` vs `CONTGATE` vs prior 3-spike `MINMARG`); (c) `B=1..128` serving Pareto (`tok/s`, `tok/J`, `MiB`).
4. Write the complete, brutally honest scientific report to **`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra42_gpu_span_confidence_256k/ASTRA42_GPU_REPORT.md`** — clearly reporting both successes and any failure/falsification gates, exact numbers, SHA-256 receipts, NVML energy totals, and exact architectural lessons!
