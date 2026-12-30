# ASTRA-31-GPU: Equilibrium-Only Clause-Bidirectional Role Binding (`C+G-NL3`) on Frozen Unified ComplexSpinor Core

**Working directory:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra31_gpu_clause_bidir_nl3/`
**Target report:** `ASTRA31_GPU_REPORT.md`
**Hardware:** Single NVIDIA RTX 3080 Laptop GPU (`8 GiB` VRAM), `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.

## 1. Scientific Motivation (Direct SOP-25 Diagnosis from ASTRA-30-GPU)

In `ASTRA-30-GPU` (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra30_gpu_contextual_nl_graph/ASTRA30_GPU_REPORT.md`), `C+G-NL2` achieved `5/6` gates PASS (`G1`, `G3`, `G4`, `G5`, `G6`), **`0/122,880` role swaps**, **`95.31%` / `95.44%` passive-voice accuracy**, and `+26.56 to +31.51 pp` gains over isolated single-word tagging, while exposing **two exact mathematical causes** of why `G2` reached `6/10` cells (`87.88%` overall) instead of `10/10`:

1. **Bare-Embedding Lexical Overfitting:** `Equilibrium alone` beat `Combined (Bare + Equilibrium)` on **all `10/10` cells** (`7,111/7,680 = 92.59%` vs `6,749/7,680 = 87.88%`, and `+13.15 pp` on $T=4096$ 3-hop!). Because held-out entities are strictly disjoint unseen names, static `bare` byte embeddings carry zero syntactic role signal and inject lexical overfitting noise from the 48 training names.
2. **Prefix-Causality Asymmetry of a 3-Word Local Window:** `93.86%` of all inexact writes lacked one operand (`4,644` missing object, `4,392` missing subject), and reversed clauses (`"As a {r}, {y} was chosen by {x}."` where `{r}` precedes `{x}`) reached **`97.95%` (`99.94%` on the leading-relation template)**, whereas active clauses (`"For {x}, {y} now serves as a {r}."`) stayed at **`89.14%–91.48%`**. Why? The frozen `ComplexSpinor` core is purely causal, so at clause-initial `{x}`, a 3-word window `(w_{i-1}, w_i, w_{i+1})` cannot see `"serves as a {r}"` arriving 4–6 words later.

**The Exact Architectural Cure (`C+G-NL3`):**
Because the external router **already triggers only at clause boundaries** (`.`, `!`, `?`, `\n`, over `<= 24` completed words in the finished clause), running a tiny **Equilibrium-Only Clause-Level Bidirectional Role Binder** over the completed word vectors of the finished clause:
- Sees the **entire completed clause** when assigning `{other, subject, object, rel_0, rel_1, rel_2}` to every word in that clause (eliminating the prefix-causality asymmetry on clause-initial `{x}`!),
- Drops `bare` byte embeddings completely (eliminating training-name lexical overfitting!),
- Remains **100.00% strictly causal at every single byte** (`0.0` max absolute logit difference on all `240/240` causal cuts!),
- Adds **`0 B`** to the frozen `ComplexSpinor` core `C` and uses **`<= 32,768` FP32 parameters** (`< 1.5%` of core `C`).

## 2. Exact Architecture Specification (`C+G-NL3`)

1. **Frozen Core Import (Zero Re-Training of `A` or `C`):**
   - Import the exact read-only `ASTRA-28` / `ASTRA-30` final `A` and `C` FP32 core arrays for seeds `24017`, `24043`, `24089` and verify their exact FP32 SHA-256 digests against `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra30_gpu_contextual_nl_graph/`.
   - **Zero bytes added to `C`**; core stays completely frozen and gradient-free during router fitting.

2. **External Router `C+G-NL3` (`<= 32,768` FP32 params, Equilibrium-Only):**
   - At clause boundary (`.`, `!`, `?`, `\n`), gather the completed ASCII words within the last `<= 96` bytes (`<= 24` words).
   - **Word Feature Extraction (Equilibrium-Only):** Use ONLY the Galilean-detrended equilibrium spinor state $\mathbf{v}_t = \mathbf{s}^{(K)}_t - \bar{\mathbf{s}}^{(K)}_{t,8}$ (NO `bare` embeddings!), pooled over the first 7 letters (first-letter weight 3), projected linearly (`256 -> 32`, normalized) into $\mathbf{h}_t^{(0)} \in \mathbb{R}^{32}$.
   - **Clause-Level Bidirectional Context Mixer (100% strictly causal because it runs ONLY on already-completed words at the clause terminator):**
     - Pass the sequence $(\mathbf{h}_1^{(0)}, \dots, \mathbf{h}_L^{(0)})$ ($L \le 24$) through a tiny **1-layer bidirectional GRU** (`hidden=32` per direction, or equivalently a 1-layer 2-head clause self-attention + FFN with relative position bias — pick whichever stays strictly `<= 32,768` FP32 params total including projection, word head, and action head, and preregister the exact parameter count and formula BEFORE any GPU run!).
     - Predict 6-class word logits `{other, subject, object, rel_0, rel_1, rel_2}` from each word's bidirectional hidden state (`64 -> 6` or `64 -> 32 -> 6`).
     - Keep the strict role-disambiguation rule (higher `subject - object` logit gets `subject`, ties rejected) and the learned action head (`none`, `write`, `query`) from role counts + punctuation flags + optional clause-summary pooled vector.
     - **Strict zero-cheating constraint:** ZERO entity name dictionaries, ZERO relation keyword dictionaries, ZERO regex/string templates in inference. All training names and held-out names remain strictly disjoint from each other and from WikiText-2 train under case-insensitive whole ASCII words (reuse and test `test_words.py`, verifying `Bria`/`Briar` whole-word safety and equal-length counterfactual substitution).

3. **Preregistration (`PREREGISTRATION.json` + `PREREGISTRATION.sha256` BEFORE ANY GPU EXECUTION):**
   - Seal exact router parameter count (`<= 32,768`), architecture, optimizer budget, seeds (`24017, 24043, 24089`), prompt suites, and all 6 pass/fail gates BEFORE touching the GPU!

## 3. All 6 Preregistered Gates (Target: Honest `6/6 PASS`)

- **`G1` (Selective Scan-Only Checkpointing, $T=8,192$, `3/3` seeds):**
  - Fresh timed comparison (`B=1, T=8,192`, 6 warm-up + 128 timed updates, `A` vs `C` vs `C-selckpt`, randomized arm order per seed) matching `ASTRA-30` protocol.
  - PASS iff `C-selckpt` strictly beats Flash `A` on ALL 3 metrics (`ms/step`, `Peak MiB`, `tok/J`) on ALL 3 seeds, with exact `0.0` max loss diff across all `384` paired updates and identical final FP32 parameter SHA-256 vs `C`.
- **`G2` (Held-Out Natural-English Multi-Hop + Overwrite + Passive Retrieval, `10/10` cells `>= 90.0%`):**
  - Exact same 10 held-out cells as `ASTRA-30`: `{one, two, three, overwrite, passive} × {T=4096, T=8192}`, `128` matched counterfactual pairs per seed (`768` prompts per cell, `7,680` prompts total across 3 seeds), strictly unseen entities + unseen active & passive/reversed write templates + normalized WikiText-2 test filler.
  - PASS iff:
    1. **ALL `10/10` cells** reach `>= 90.0%` (`>= 692/768`),
    2. Margin `>= +75.0 pp` (`>= 576/768`) over BOTH Flash `A` and bare `C` in every cell,
    3. Scrambled-target null `<= 10.0%` (`<= 76/768`) in every cell,
    4. All `240/240` causal-cut tests (`0.0` max absolute FP32 logit diff through cut, exact SHA-256 match) pass cleanly!
- **`G3` (Single Unified Checkpoint, `3/3` seeds):**
  - On 64 pinned `8,192`-byte WikiText-2 test windows per seed: `C+G-NL3` beats `A` on `3/3` seeds, stays within `<= 0.005` nats/byte of bare `C`, and commits **`0` false byte overrides** across all `1,572,864` positions.
  - On `256` mod-32 phase rollouts at $T=4,096$ per seed (`768` total): `C+G-NL3` achieves `768/768` exact trajectories vs `0/768` for `A`.
- **`G4` (CUDA-Graphed Serving at $T=8,192$, $B \in \{1, 8, 32, 64, 128\}$):**
  - Online routing + graph updates + feedback inside the measured 32-step cached decode path.
  - PASS iff `12/12` required `B in {8, 32, 64, 128} × 3 seeds` comparisons strictly beat Flash `A` on ALL 3 metrics (`tok/s`, `Peak MiB`, `tok/J`), AND `0` mismatches between online serving and bulk inference!
- **`G5` (Double-Discovery Causal Ablations — Proving BOTH SOP-25 Fixes!):**
  - Same frozen core `C`, same prompts, same optimizer budget:
    1. **Context Ablation:** `C+G-NL3` (`Equilibrium + Clause-Bidir`) vs `Equilibrium + 3-word window` (from `ASTRA-30` architecture) vs `Equilibrium + Isolated` (zero neighbor context) — PASS iff `Clause-Bidir` beats `Isolated` by `>= 10 pp` on all 6 multi-hop/passive cells AND beats `3-word window` on ALL 4 multi-hop (`two`/`three`) cells!
    2. **Feature Ablation:** `C+G-NL3` (`Equilibrium-only + Clause-Bidir`) vs `Bare+Equilibrium + Clause-Bidir` vs `Bare-only + Clause-Bidir` — PASS iff `Equilibrium-only` beats `Bare-only` on all 10 cells and beats or ties (`>= -0.5 pp` margin, report exact numbers honestly!) `Bare+Equilibrium` overall!
    3. **Temporal Overwrite Ablation:** `first`-write collapses to `<= 15%` with `>= 85%` stale-value return at both $T=4,096$ and $T=8,192$.
- **`G6` (Zero-Float Stdlib Audit + Mutation Suite + `3× R4`):**
  - Pure-stdlib zero-float `verify_audit.py` + `mutations.py` (`>= 1,500` targeted semantic + integrity mutations, `100%` killed, `0` survivors) + `run_r4.py` (`-I -B`, `-I -O -B`, `-I -B -W error` byte-identical on BOTH `verify_audit.py` and `mutations.py`) + `SHA256SUMS` + `SERVING_NL3.svg`.

## 4. Strict Host Guard, Cleanup & Reporting Discipline

- **Host Resource Guard:** Use `--min-mem-gib 8 --require-gpu-idle` (or check `MemAvailable >= 8 GiB` and `nvidia-smi < 300 MiB` before every GPU worker), run GPU workers strictly sequentially (1 at a time!), keep peak CUDA memory `< 6.5 GiB`, flush JSON/CSV before teardown, verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` on exit!
- **Complete Self-Containment & Zero Leaks:** Do NOT include `/home/<user>` paths, internal workflow IDs (`Track S*`/`EXP-*`/`SOP-*`/`LPI-*`), or model/CLI/vendor names inside `ASTRA31_GPU_REPORT.md` or `verify_audit.py` (keep it ship-ready for `Moissanite-Labs/kernels`!).
- **Honesty Above All:** If any gate fails, report FAIL honestly with exact root-cause failure counts — NEVER tune thresholds after viewing test results.
