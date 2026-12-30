# ASTRA-28-GPU · Unified Natural-Language `ComplexSpinor-1Step + Salience Graph-Memory` (`C+G-NL`) & Selective Checkpointing on RTX 3080

## Mission (Closing Every Honest Limitation of `ASTRA-26-GPU`)
`ASTRA-26-GPU` (`Moissanite-Labs/kernels`, `studies/complex-spinor-graph-memory-serving/`) proved that CUDA-graphed `ComplexSpinor-1Step` (`C`) beats Flash SDPA (`A`) on all 3 serving metrics from `B=1` (`70.20x` faster, `117x` less VRAM, `83.40x` more energy efficient at `B=128, T=8192`) and that attaching a `3,200 B` deterministic graph-memory layer (`C+G`) achieves `2,304/2,304` (`100%`) 1–3 hop retrieval at `T=4096..8192` with `47.9x` speedup and `97.5x` less VRAM at `B=128`.

However, `ASTRA-26-GPU` honestly flagged **three remaining scientific gaps**:
1. **Typed byte protocol vs natural prose:** `G` used supervised coarse byte classes with high-byte entity tokens (`128–255`), not pure ASCII English prose with unseen paraphrases and temporal fact overwrites.
2. **Task-specific checkpoints vs one unified model:** `ASTRA-26-GPU` used separate WikiText-2, phase, and retrieval fits rather than ONE jointly trained checkpoint evaluated across all tasks simultaneously.
3. **`G2` training checkpointing (`2/3` seeds):** Full-block reentrant checkpointing cut peak VRAM from `547` to `235.6 MiB` (`< A`'s `339.5 MiB`), but lost on speed/energy on 1 of 3 seeds (`24017`) due to recomputing full MLP blocks.

**Your job in `ASTRA-28-GPU` is to test whether we can close ALL THREE gaps simultaneously on the RTX 3080 Laptop GPU (8 GiB VRAM) under strict preregistration, adversarial nulls, and zero-survivor mutation auditing:**
- **Reference codebase (READ-ONLY — do NOT modify):** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra26_gpu_spinor_graph/` (reuse the exact verified TwoSum Triton scan `kernel_scan.py`, `models.py`, and pinned WikiText-2 parquet splits!).

## Host & GPU Resource Guard (MANDATORY)
- Wrap EVERY GPU execution in:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- ...`
- Initialize `cuda:0` before `reset_peak_memory_stats`, assert `torch.cuda.memory_allocated() == 0` on exit, and verify post-exit `nvidia-smi` `< 50 MiB`.
- Poll real NVML (`pynvml`, ~5 ms) on GPU 0 for every timed training and serving span; report `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` with explicit board-power-only disclaimer (no idle subtraction).
- Seeds: `24017`, `24043`, `24089` (matched paired comparisons on all 3 seeds).
- Seal `PREREGISTRATION.json` + `PREREGISTRATION.sha256` BEFORE the first GPU run!

## Architecture & Scientific Design

### 1. Selective Scan-Only Checkpointing (`C-selckpt`, Fixing `G2`!)
Instead of checkpointing the entire transformer/spinor residual block (which wastes time recomputing FFN/MLP matmuls in backward), checkpoint **ONLY the memory-heavy scan/recurrence activations** (or fuse/checkpoint only the complex scan input-to-output segment) while keeping cheap FFN activations, OR use non-reentrant selective checkpointing (`use_reentrant=False`) profiled on RTX 3080!
- Measure matched 128-step WikiText-2 training at `T = 8,192` (`B = 1`, `8,192` tokens/step, same 2.24M params, BF16 autocast, FP32 master weights, AdamW `0.002`, clip `1.0`, no TF32) across all 3 seeds for:
  - `A`: Flash-only causal SDPA + RoPE
  - `C`: uncheckpointed `ComplexSpinor-1Step`
  - `C-selckpt`: selective scan-only checkpointed `ComplexSpinor-1Step`
- Verify bitwise/tight numerical parity of per-step losses and final parameter digests between `C` and `C-selckpt`!
- **Preregistered Gate `G1` (Simultaneous Training Crossover):** `C-selckpt` strictly beats `A` on ALL THREE metrics (`ms/step`, `peak MiB`, AND `NVML tok/J`) on **ALL `3/3` seeds**!

### 2. Pure Natural-Language Multi-Hop & Temporal-Overwrite Prose Benchmark (`G2`)
Design a **100% pure printable ASCII UTF-8 English prose** benchmark (ZERO synthetic bytes `>= 128`, ZERO fixed artificial delimiters like `|` or `~`!) embedded inside realistic WikiText-2 prose distractor paragraphs at distances **`T = 4,096` and `T = 8,192`**:
- **Strict Train/Test Disjoint Split (Zero Entity OR Template Leakage!):**
  - **Disjoint entity vocabulary:** Train uses Entity Set A (`48` ordinary English proper names & objects, e.g. `Arthur`, `Beacon`, `cedar`, ...); Test uses **100% unseen** Entity Set B (`48` completely disjoint multi-character English names/nouns, e.g. `Nadia`, `Harbor`, `velvet`, ...)!
  - **Disjoint natural-language relation phrasings (Paraphrase Generalization!):** Train uses Phrase Templates T1 (e.g., `"X owns Y."`, `"X borders Y."`, `"X reports to Y."`, `"Question: what does X own?"`); Test uses **unseen paraphrased English sentences** T2 (e.g., `"The item belonging to X is Y."`, `"Right across from X lies Y."`, `"X works directly under Y."`, `"Tell me what belongs to X:"`)!
  - **Four Hard Evaluation Sub-Suites (128 matched counterfactual pairs per seed per distance = 384 queries/cell):**
    1. **1-hop unseen entity + unseen paraphrase** at distance `4,000` & `8,000` bytes
    2. **2-hop chained unseen prose** at distance `4,000` & `8,000` bytes
    3. **3-hop chained unseen prose** at distance `4,000` & `8,000` bytes
    4. **Temporal Overwrite / Contradiction Resolution** (fact `X -> Y_old` appears early, later overwritten by `X -> Y_new` in an unseen phrasing -> MUST return `Y_new`, NOT `Y_old`! Report BOTH accuracy on `Y_new` and stale-error rate on `Y_old`!)
- **Mandatory Adversarial Controls:**
  - **Scrambled-edge null:** permute stored target spans across occupied edges in the cartridge at query time (must collapse near chance!).
  - **Stale-overwrite null / FIFO-reversed check:** verify overwrite ordering is genuinely temporal.
  - **Strict Causality Check (`>= 64` paired causal cut tests):** mutate EVERY byte strictly after the cut (including post-query suffix) -> max absolute logit discrepancy MUST be `0.0` (bitwise identical FP32 SHA-256)!

### 3. Unified Single-Checkpoint `ComplexSpinor-1Step + Salience-Gated Prose Graph-Memory` (`C+G-NL`)
- **ONE SINGLE JOINTLY TRAINED CHECKPOINT PER SEED** (same `2.24M` parameter core trained jointly on WikiText-2 natural prose + short `<= 256 B` natural-language relational training episodes + mod-32 phase sequences — NO separate task-specific core weights!).
- **How `G-NL` Works (Braiding SpinorFlow `W_mem` Bare-vs-Equilibrium Salience + Deterministic Symbolic Graph Layer):**
  - At sentence/clause boundaries (`.`, `?`, `!`, `\n`), a compact learned **bare-vs-equilibrium spinor salience & relation router** (operating on centered bare input embeddings $\mathbf{u}_i = \mathbf{s}^{(0)}_i - \boldsymbol{\mu}_0$ and detrended equilibrium spinor states $\mathbf{v}_i = \mathbf{s}^{(K)}_i - \mathbf{s}^{\text{slow}}_i$, total router params `< 3%` of core, `0 B` core parameter bloat, width-scaled weight decay `wd_q`!) identifies:
    1. Whether the completed clause is a `WRITE` (extracting `(subject_span, relation_class, object_span)` via learned token-salience pointers over the local causal clause buffer `L <= 96` bytes!), a `QUERY` (extracting `(subject_span, relation_chain[1..3])`), or `NONE` (ordinary WikiText prose!).
    2. Commits exact UTF-8 byte spans `(key_hash -> value_span)` into a compact, fixed-capacity per-sequence deterministic graph table (FIFO with **exact temporal overwrite** when `(subject, relation)` already exists!).
    3. On a `QUERY` hit, deterministically traverses 1–3 hops in the graph table and injects the retrieved UTF-8 multi-byte target span sequentially (causal byte-by-byte emission with exact logit/state update!), falling back seamlessly to the dense `C` logits on misses!
- **Be 100% Honest About What Is Learned vs Structured:** Document clearly in `REPORT.md` the exact router parameter count, what supervision signals trained the router (only short `<= 256 B` episodes from Entity Set A / Template Set T1!), exact zero-shot generalization to unseen Entity Set B + unseen Paraphrase Templates T2, exact trigger precision/recall, false-override count on WikiText-2, AND any failure cases!

### 4. Preregistered Gates (`G1`–`G6`)
- **`G1` (Selective Checkpointed Training):** `C-selckpt` beats `A` on `ms/step`, `peak MiB`, AND `NVML tok/J` on `3/3` seeds at `T = 8,192`.
- **`G2` (Unified Natural-Language Prose Retrieval at `T = 4,096` & `8,192`):** Single unified `C+G-NL` checkpoint achieves `>= 85%` exact multi-byte match on unseen-entity + unseen-paraphrase 1-hop, 2-hop, 3-hop, AND temporal-overwrite queries (beating `A`, bare `C`, and scrambled-edge null by `>= +60 pp`), with `0.0` causal discrepancy across all `>= 64` causal cut tests!
- **`G3` (Single-Checkpoint Multi-Task Preservation — WikiText-2 + Phase):** The SAME unified `C+G-NL` checkpoint beats `A` on WikiText-2 test NLL at `T = 8,192` (`3/3` seeds) with degradation over bare unified `C` `<= 0.005` nats/byte, AND retains strong `T = 4,096` `mod-32` phase extrapolation advantage over `A` and `R`!
- **`G4` (CUDA-Graphed Batched Serving at `T = 8,192`, `B = 1, 8, 16, 32, 64, 128`):** Unified `C+G-NL` beats `A` on ALL THREE serving metrics (`tok/s`, `peak MiB`, `NVML tok/J`) on `3/3` seeds from `B <= 8` through `B = 128` (and measure exact `B = 1` & `B = 128` ratios!).
- **`G5` (Ablation — Bare-vs-Equilibrium Salience & Overwrite Control):** Ablate (a) bare-only vs equilibrium-only vs combined `[s^(0); s^(K)]` salience router on unseen paraphrases, and (b) disable temporal overwrite (verify overwrite accuracy collapses while stale error spikes!).
- **`G6` (Portable Audit & `3x R4` Parity):** Standalone CPU-only `verify_audit.py` + `mutations.py` (`0` bare `assert`s, `>= 250` mutations with `100%` kill rate / `0` survivors), `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout SHA-256, complete `SHA256SUMS`, clean SVG scaling chart, and `ASTRA28_GPU_REPORT.md`!

## Deliverables in `$PWD`
- `PREREGISTRATION.json`, `PREREGISTRATION.sha256`
- Clean modular Python scripts + `verify_audit.py`, `mutations.py`, `run_r4.py` (`0` bare `assert`s)
- Primary CSV/JSON measurement files (`TRAIN.csv`, `DECODE.csv`, `NL_RETRIEVAL.csv`, `WIKITEXT.csv`, `PHASE.csv`, `ABLATIONS.csv`, `WORKERS.csv`, `VERDICTS.json`, `MUTATIONS.json`, `R4.json`, `r4/*.stdout`, `SERVING_NL.svg`)
- `ASTRA28_GPU_REPORT.md` (honest, exact, zero speculation, explicit scope limits & NVML board-power disclaimer)
- `SHA256SUMS` (verified via `sha256sum -c SHA256SUMS`)
