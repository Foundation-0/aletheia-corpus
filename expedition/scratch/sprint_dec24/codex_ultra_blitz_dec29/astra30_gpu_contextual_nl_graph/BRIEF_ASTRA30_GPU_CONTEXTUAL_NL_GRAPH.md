# ASTRA-30-GPU: Contextual Role-Binding Natural-English Graph-Memory Layer + Unified ComplexSpinor-1Step Core (`6/6` Preregistered Gates on RTX 3080)

## Context & Exact SOP-25 Root-Cause Diagnosis from `ASTRA-28-GPU`

In `../astra28_gpu_unified_nl_graph/` (read-only reference — DO NOT modify!), `ComplexSpinor-1Step + Graph-Memory` passed **5/6** preregistered gates on the RTX 3080 Laptop GPU:
- `G1` (Selective scan-only checkpointing, $T=8,192$): **PASS** (`3/3` seeds strict wins over Flash SDPA `A` in `ms/step`, `MiB`, `tok/J`, `0.0` loss diff, identical FP32 param digests vs `C`).
- `G3` (Single unified checkpoint): **PASS** (`768/768` exact mod-32 phase trajectories vs `0/768` for `A`; WikiText-2 $T=8,192$ NLL `1.614–1.620` vs `2.871–3.288` for `A`; `0` false overrides across `1,572,864` positions).
- `G4` (CUDA-graphed serving, $T=8,192$): **PASS** (`B=8..128` wins all 3 metrics).
- `G5` (Temporal overwrite + salience ablations): **PASS** (`first`-write collapse `90.4–91.2%` stale error; `combined` beat both `bare` and `equilibrium` on 8/8 cells).
- `G6` (Audit): **PASS** (`998/998` mutations killed, `0` survivors, `192/192` exact causal cuts).

**Exact Root Cause of `G2` Failure (`86.77%` overall, `4/8` cells >= 85%):**
- Query parsing was already `100.00%` precision (`6,114/6,114`) and `99.51%` recall.
- The ONLY bottleneck was per-edge write recall (`90.91%`, `89,372/98,304`), which compounded geometrically across hops (`0.909^1 = 90.9%` 1-hop PASS, `0.909^2 = 82.6%` 2-hop `84.6–84.9%`, `0.909^3 = 75.1%` 3-hop `79.8–83.2%`).
- Why was single-edge write recall stuck at `90.91%`? Because the `ASTRA-28` word tagger (`112 -> 64 -> 5`) classified each word in **strict isolation** (no neighboring-word context), AND `ASTRA-28` relied on a fixed `subject-before-object` ordering heuristic that could not handle passive / reversed-operand English phrasings!

## Working Directory & Hardware Rules

- **Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra30_gpu_contextual_nl_graph/`
- **Required final report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra30_gpu_contextual_nl_graph/ASTRA30_GPU_REPORT.md`
- **GPU & Venv:** Real RTX 3080 Laptop GPU (8 GiB VRAM) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1`). Do **NOT** use `/usr/bin/python3` for PyTorch. Keep all runs single-process sequential on GPU, check `nvidia-smi` free before each worker, use `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, chunk logits `< 8 GiB`, verify `torch.cuda.memory_allocated() == 0` and leave GPU `< 50 MiB` at exit!
- **Real NVML Telemetry:** Measure real `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` via `pynvml` / `nvidia-smi` during all GPU runs (with `B, T` and disclaimer).
- **Zero Cheating / Strict Whole-Word Counterfactual Integrity:**
  - Seal `PREREGISTRATION.json` + `PREREGISTRATION.sha256` BEFORE ANY GPU WORK!
  - Fix the whole-word counterfactual substitution bug from Day 0 (NEVER substring replace `"Bria"` inside `"Briar"`; unit-test whole-word substitution before launching GPU runs!).
  - ZERO test entity dictionaries, ZERO regex/keyword lookup tables for entity names or relation nouns at inference! Every entity role (`subject`, `object`), relation type (`mentor`, `friend`, `partner`), and clause action (`none`, `write`, `query`) MUST come strictly from the learned lightweight neural router operating on the frozen unified `ComplexSpinor` representations (`bare` + `equilibrium`)!

## Architectural Innovation to Build & Verify

### 1. Contextual Clause-Local Role-Binding Router (`C+G-NL2`, `<= 32,768` params / `< 1.5%` of core, `0 B` core bloat)
Reuse the verified `ComplexSpinor-1Step` core (`2,240,256` FP32 params, 4 complex scan blocks, TwoSum kernel from `../astra28_gpu_unified_nl_graph/`, pinned WikiText-2 raw-v1 split and 3 seeds `24017, 24043, 24089`), keeping the **exact same single unified checkpoint per seed** trained jointly on WikiText-2 + mod-32 phase + short relational episodes.

Upgrade ONLY the lightweight external router (fitted on frozen `C` representations with zero gradients into `C`) with TWO clean, causal mechanisms:
1. **3-Word Contextual Window (`[w_{t-1}, w_t, w_{t+1}]`) at Clause Commit:** When a clause boundary byte (`. ! ? \n`) arrives, the 96-byte causal clause buffer contains the sequence of words $w_0, \dots, w_{L-1}$ ALREADY observed before the boundary (100% strictly causal — zero lookahead past the boundary byte!).
   - Each word $w_t$ gets a compact projected dual-spinor feature $z_t \in \mathbb{R}^{24}$ (built from centered `bare` embedding + causal 8-pos detrended `equilibrium` state of the frozen `C` core, with width-scaled `wd_q` on the projection).
   - A tiny learned **contextual role-binding tagger** sees the 3-word window $[z_{t-1}, z_t, z_{t+1}]$ (with zero boundary padding) and predicts **6 mutually exclusive word roles**:
     `{other, subject, object, rel_mentor, rel_friend, rel_partner}`!
   - Crucially, predicting `subject` vs `object` directly from `[z_{t-1}, z_t, z_{t+1}]` **eliminates the hardcoded subject-before-object heuristic** AND resolves ambiguous sentence-initial words (`"For Opal, Lola now serves as a mentor."` vs `"Lola is mentored by Opal."` vs `"Opal has Lola as a mentor."`)!
   - A tiny learned clause-event classifier consumes pooled clause role/relation counts + punctuation features to predict `{none, write, query}`.
   - Keep total router parameter count strictly `<= 32,768` FP32 params (`<= 128 KiB`, `< 1.5%` of core), and measure exact router latency overhead inside CUDA-graphed serving!

### 2. Harder Held-Out Natural English Evaluation (Including Passive / Reversed-Operand Phrasings!)
Extend the disjoint 48-train / 48-test held-out name split (zero overlap with WikiText train) and unseen test sentence templates with **FIVE** held-out retrieval suites at BOTH $T=4,096$ and $T=8,192$ (`10` cells total, `128` counterfactual pairs = `256` prompts/seed = `768` prompts pooled per cell -> `7,680` total held-out prompts!):
1. **`one`** (1-hop active unseen paraphrases)
2. **`two`** (2-hop unseen paraphrases)
3. **`three`** (3-hop unseen paraphrases)
4. **`overwrite`** (temporal fact update at distance 4,000/8,000 -> newer fact overrides older fact)
5. **`passive`** (**REVERSED-OPERAND / PASSIVE VOICE** unseen paraphrases where the grammatical object appears BEFORE the grammatical subject, e.g., `"Lola is guided as a mentor by Opal."` or `"As a partner, Vera relies on Maya."` vs `"Maya is partnered with Vera."` — verifying that the contextual router genuinely binds `subject` and `object` roles rather than taking first-entity = subject! Include both 1-hop and 2-hop passive/mixed chains!)

### 3. Six Preregistered Pass/Fail Gates (`G1`–`G6` — Target `6/6 PASS`!)
1. **`G1` (Selective Scan-Only Checkpointing, $T=8,192$):** `C-selckpt` strictly beats Flash SDPA `A` on ALL 3 metrics (`ms/step`, peak `MiB`, `tok/J`) on `3/3` seeds, with `0.0` max absolute loss difference vs `C` and identical final FP32 parameter SHA-256 digests (`3/3` seeds). (Verify fresh on RTX 3080 — reuse pinned `TwoSum` kernel & protocol.)
2. **`G2` (Held-Out Natural-English Multi-Hop + Overwrite + Passive Retrieval):** Across ALL **10/10** cells (`{4096, 8192} × {one, two, three, overwrite, passive}`):
   - `C+G-NL2` exact accuracy **`>= 90.0%`** (`>= 692/768`) in EVERY SINGLE ONE of the 10 cells (raising the bar from `85%` to `90%`!),
   - Margin **`>= 75 pp`** over BOTH Flash `A` and bare `C` in every cell,
   - Seeded scrambled-target null **`<= 10.0%`** in every cell,
   - **`100%` (`240/240`) exact causal cuts** (`0.0` max FP32 diff through cut byte, identical SHA-256s).
3. **`G3` (Single Unified Checkpoint):** Same frozen `C` core per seed beats `A` on WikiText-2 $T=8,192$ NLL on `3/3` seeds (`C+G-NL2` within `<= 0.005` nats/byte of bare `C`, tracking false overrides) AND achieves **`768/768` (`100%`)** exact mod-32 phase trajectories at $T=4,096$.
4. **`G4` (CUDA-Graphed Serving, $T=8,192, B \in \{1, 8, 32, 64, 128\}$):** `C+G-NL2` strictly beats Flash SDPA `A` on ALL 3 metrics (`tok/s`, peak `MiB`, `tok/J`) on `3/3` seeds from `B=8` through `B=128`, with real NVML power/energy telemetry and a clean publication SVG chart (`SERVING_NL2.svg`).
5. **`G5` (Causal Ablations — ALL THREE MANDATORY!):**
   - **Context-Window Ablation (`isolated 1-word` vs `3-word contextual`):** Directly proves on the SAME frozen `C` cores and SAME 10 cells that removing neighboring-word context drops multi-hop & passive accuracy sharply (validating the SOP-25 root-cause diagnosis causally!).
   - **Dual-Feature Ablation (`bare` vs `equilibrium` vs `combined`):** Reports all 3 routers across all 10 cells.
   - **Temporal Overwrite Ablation (`overwrite` vs `first`-write):** Intact `>= 90%`, `first`-write collapses `<= 15%` with stale error `>= 85%` at both distances.
6. **`G6` (Zero-Cheating Audit & Mutation Suite):**
   - Pure-stdlib CPU verification (`verify_audit.py`, zero floats in SHA/verdict checks, zero bare `assert`s) re-derives all verdicts + replays CPU graph routing & ablations from shipped CSVs/detectors!
   - `3× R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical on BOTH `verify_audit.py` and `mutations.py`.
   - `>= 500` targeted mutations killed with **`0` survivors** (covering CSV, verdicts, source, gate decisions, graph replay, passive role reversal, context ablation, overwrite ablation, causal cuts, and preregistration seals!).
   - Seal all deliverables in `SHA256SUMS` (`sha256sum -c SHA256SUMS` RC=0).
   - Zero `/home/` host paths in report/code/CSVs, zero `WEIGHTS` left unsealed, and GPU cleanly idle (`< 50 MiB`) at exit!

Write the complete, concise, honest report to `ASTRA30_GPU_REPORT.md` (if any gate fails, report it starkly and diagnose why — never move a preregistered goalpost!).
