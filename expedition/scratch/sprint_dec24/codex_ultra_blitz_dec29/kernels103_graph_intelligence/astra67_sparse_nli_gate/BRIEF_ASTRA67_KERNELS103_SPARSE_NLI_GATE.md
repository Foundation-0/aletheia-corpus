# Brief: ASTRA-67 — SOP-27 Sparse Clause-Local Triple-Entailment Gate (`Sparse-NLI-Gate`) on Dual+Fresh Triple Holdout (`T1/T2/T3`) + Conditional Zero-Retune `OOD-58` & `512K` (RTX 3080 GPU)

## Context & SOP-27 Bedrock Diagnosis (`ASTRA-58` -> `ASTRA-64` -> `ASTRA-66`)
Across three pre-registered GPU studies on `Moissanite-Labs/kernels#103`, we systematically isolated the EXACT remaining bottleneck of constant-VRAM long-context graph memory:
1. **`SPAN-PTR-v2` extraction is solved:** `5,760/5,760` on `OOD-58`, `540/540` on `T1`, `534/540` on fresh `T2` (`216/216` T1 & `209/216` T2 with annotated actions).
2. **32-slot `ledger48` constant-VRAM scaling is solved:** flat `~3.2 GiB` VRAM from `16K` to `512K` at `6,100–7,400 tok/s`.
3. **Why EVERY hidden-state probe & small local transformer (`Arm 0a`, `Arm 0b`, `Arm 3a_ref`, `Arm 3R_NoLedger`, `Arm 3R_Full`) STILL failed `G1–G6` in `ASTRA-66`:**
   - Removing the layer-17 `1,536 -> 24` bottleneck vaulted `3R_Full` from `59 -> 146/216` on `T1` and `54 -> 115/216` on `T2` (`0` false deletions, `72/72` possessive negations rejected on BOTH `T1` and `T2`).
   - **YET** `Arm 0a` (`157/121`), `0b` (`147/112`), and `3R_Full` (`146/115`) ALL stalled on the exact same unseen epistemic/contrastive surface phrasings (`"As things stand..."` 70/72 abstained; `"It is now certain..."` 48/72 abstained; `"We can confirm..."` 46/72 abstained; `"Someone else, not Y"` 28/72 falsely written).
   - **The SOP-27 Bedrock Equation:** Fitting a `3,072`-dimensional discriminative readout on ONLY `~8` distinct training templates per class (`57 / 7`) leaves a `3,064`-dimensional nullspace of arbitrary syntax directions! It threw away layers `23..27` AND `lm_head` of the **ALREADY-RESIDENT** `Qwen2.5-1.5B-Instruct` — a model pretrained on trillions of tokens that ALREADY understands English epistemic assertion (`"As things stand"`, `"We can confirm"`, `"It is now certain"`), attribution (`"Alice claimed that"`), counterfactuals, revocation, and contrastive negation (`"Someone else, not Y"`)!
   - **Why the old `ASTRA-58` prompt failed (`0/72` on `OOD-58`) vs why `Sparse-NLI-Gate` is fundamentally different:**
     - Old `ASTRA-58` ran a single ambiguous 3-way prompt (`A/N/R`) WITHOUT conditioning on the extracted triple `(x, r, y)` and WITHOUT factoring orthogonal epistemic axes (assertion vs revocation vs denial vs irrealis/attribution).
     - **CRITICAL SYSTEMS INSIGHT (Why `Sparse-NLI-Gate` stays `O(1)` VRAM and `~6,000 tok/s` at `512K`!):** `SPAN-PTR-v2` already filters out `>99%` of neutral filler clauses! Only the tiny sparse subset of clauses that emit a valid `(x, r, y)` candidate proposal (`~16–40` clauses in an ENTIRE `16K–512K` stream!) ever trigger the clause-local `Sparse-NLI-Gate` 1-token prefill forward pass on the **ALREADY-RESIDENT** frozen `Qwen2.5-1.5B-Instruct` (`0 B` extra model weights, zero autoregressive decoding, strictly clause-local with zero history)!

## Mission (`ASTRA-67`, RTX 3080 GPU via `host_resource_guard.py`)
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/astra67_sparse_nli_gate`.
Reuse fixed infrastructure cleanly from:
- `../astra66_residual_adapter/` (exact `T1` and `T2` definitions/generators & verification design)
- `../astra64_scope_gate/` (exact `train` / `val` / `T1` splits)
- `../../astra58_gpu_prompt_cascade_512k/` (`engine55.py`, `fit58.py`, `bank55.py`, `semantic58.py`, `ledger48.py`, `OOD-58` fixtures for strictly conditional escalation ONLY!).

### 1. Fixed Infrastructure & Triple Holdout (`T1`, `T2`, AND Brand-New Unseen `T3`)
- Frozen offline BF16 `Qwen2.5-1.5B-Instruct` (`HF_HUB_OFFLINE=1`, `WEIGHTS=0` saved on disk), original BPE + clause resets, reconstructed `SPAN-PTR-v2` (verify bit-exact `384/384` archived dev parity per seed `24017, 24043, 24089`), original 32-slot `ledger48`.
- Exact same `ASTRA-64/66` training (`224 x 14` probes/seed) and validation (`72 x 14` probes/seed) splits.
- **Anti-Overfit TRIPLE Held-Out Test Battery (ALL locked in `PREREGISTRATION.json` BEFORE running!):**
  - **`T1`:** Exact `ASTRA-64/66` test battery (`3,024` matched probes + `216` retrieval questions across `4K/8K/16K`).
  - **`T2`:** Exact `ASTRA-66` fresh-syntax battery (`3,024` matched probes + `216` retrieval questions across `4K/8K/16K`).
  - **`T3` (BRAND-NEW 3rd Disjoint Fresh-Syntax Holdout):** Deterministically generated from fresh seeds (`seed + 167000`) with **43 brand-new frames** verified programmatically to have **ZERO normalized overlap** with ALL of (`train`, `val`, `T1`, `T2`, pointer train, AND `OOD-58`), disjoint generated entity names, and fresh neutral prose — testing tough adversarial phrasing across all 7 classes (e.g., double-clause assertions, official confirmation/present-status assertions, passive/active dismissals, negative-polarity items / `"neither ... nor"` / `"far from being"` / `"mistakenly thought to be"` / `"not actually"` negations, subjunctive counterfactuals, hearsay/secondhand quotes, and underspecified mentions)! `3,024` matched probes + `216` retrieval questions across `4K/8K/16K`.

### 2. The `Sparse-NLI-Gate` Mechanism & Matched Experimental Arms
When (and ONLY when) `SPAN-PTR-v2` emits a valid `(x, r, y)` proposal on closed clause `C`, evaluate a **fixed, pre-registered, strictly clause-local single-token forward pass** on the already-resident frozen `Qwen2.5-1.5B-Instruct` (`lm_head`, 1 forward pass, ZERO decoding loop, ZERO history, ZERO gold spans/entity lists, ZERO peeking at `T1/T2/T3/OOD-58` when authoring prompts!).
Design the factored semantic verification cleanly (lock exact prompt strings in `PREREGISTRATION.json` BEFORE any run!):
- Extract a compact **factored semantic log-odds vector** `u(C, x, r, y) ∈ R^K` (keep `K` tiny, e.g. 4–5 scalar log-odds from Yes/No or single-letter `lm_head` logits on the clause + extracted triple `(x, r, y)`):
  1. **`q_assert` (Current/Updated Direct Assertion):** Given ONLY clause `C`, does the author directly state as a current fact (or direct update) that `x`'s `r` is `y`? (Answer `Yes` ONLY for direct factual statements/updates; `No` for negations, revocations/dismissals, hypotheticals, quotes/rumors attributed to others, or vague mentions.) -> `logit(Yes) - logit(No)` (with canonical whitespace/case token-set logsumexp!).
  2. **`q_revoke` (Explicit Revocation/Dismissal):** Given ONLY clause `C`, does the author directly state that `x`'s `r` (`y`) has ended, been dismissed, stepped down, or been revoked (without replacing them with `y`)? -> `logit(Yes) - logit(No)`.
  3. **`q_negate` (Direct Denial/Negation):** Given ONLY clause `C`, does the author directly deny or negate that `x`'s `r` is `y` (e.g., `"not"`, `"no longer"`, `"never"`, `"someone else, not y"`)? -> `logit(Yes) - logit(No)`.
  4. **`q_irrealis` (Hypothetical / Quoted / Ambiguous Non-Commitment):** Given ONLY clause `C`, is the claim about `x`'s `r` being `y` merely hypothetical, counterfactual, attributed/quoted from someone else, or ambiguous/unconfirmed? -> `logit(Yes) - logit(No)`.
  - *(Note on latency: You may evaluate these 4 tiny ~45-token single-pass queries batched together on the RTX 3080 ONLY for the ~16–40 clauses per stream where `SPAN-PTR-v2` produces a valid proposal — verify and report exact NLI invocation count & amortized `tok/s`!)*

Compare **6 matched arms** (plus `Arm 4` ceiling) under the EXACT same pre-registered protocol:
- **`Arm 0a` (`Probe_Baseline`):** Exact `ASTRA-64/66` linear probe (`13,831`p, `(0,0)` tie-break). Reproduces `157/216` T1 & `121/216` T2 cleanly.
- **`Arm Z0` (`SparseNLI_ZeroShot`, `0` learned parameters!):** Direct hand-fixed zero-shot logit mapping from the 4 scalar log-odds `[q_assert, q_revoke, q_negate, q_irrealis]` -> 4 class scores `[W, R, J, B]` (zero gradient updates! Only the 2D `(activity, direction)` cut is selected on validation!). Proves pure pretrained zero-shot linguistic generalization with **ZERO** training-template overfitting!
- **`Arm Z1` (`SparseNLI_Calibrated`, `<= 40` learned parameters!):** A tiny `<= 40`-parameter linear logistic calibrator mapping `[q_assert, q_revoke, q_negate, q_irrealis, pointer_margin, has_live_key, same_value, conflicting_value]` -> 4 class logits `[W, R, J, B]`, fit via L2-regularized AdamW/LBFGS on the exact `ASTRA-64` training split, + structural absent-key `RETRACT` mask, + validation-only cut selection (test BOTH min-L1 and conservative validation cut selection — lock ONE deterministic validation-only selector in `PREREGISTRATION.json` BEFORE fitting!).
- **`Arm Z1_ObjGuard` (`SparseNLI_Calibrated + ObjectGuard`):** Same trained `Arm Z1` weights & validation-locked cut + deterministic object-guarded `RETRACT(key, expected_obj)`.
- **`Arm Z2` (`SparseNLI_ProbeFusion_ObjGuard`):** Tiny calibrated combination of `Arm Z1` semantic log-odds + `Arm 0a` 4-class probe logits + ledger flags + structural key/object-guarded `RETRACT` (`<= 64` fusion params on top of frozen `Arm 0a`).
- **`Arm 4` (`Annotated_Ceiling`):** Same `SPAN-PTR-v2` + gold actions on `T1`, `T2`, `T3`.

### 3. Validation-Only Cut Selection (Learn from `ASTRA-66`'s `0b` Lesson!)
- In `ASTRA-66`, naive symmetric midpoint centering (`0b`) shifted `activity_cut` UP to `+1.55` on 2/3 seeds and hurt recall (`157 -> 147`).
- Lock ONE clean, principled, validation-only selector in `PREREGISTRATION.json` BEFORE fitting: e.g., minimize validation violation sum, maximize validation raw accuracy, then **keep `(0.0, 0.0)` whenever `(0.0, 0.0)` is already optimal-feasible on validation** (since calibrated cross-entropy logits already place the Bayes decision boundary at `0.0`!), falling back to minimum `|a| + |d|` among validation-optimal feasible points (and explicitly log BOTH `(0.0, 0.0)` and the selected validation cut in `OPERATING_POINTS.csv`!).

### 4. Strict Pre-Registered Pass/Fail & Conditional Zero-Retune `OOD-58` + `64K / 256K / 512K` Escalation!
- Keep the EXACT `ASTRA-64/66` per-seed gates `G1..G6` across ALL 3 seeds (`24017, 24043, 24089`) on **ALL THREE held-out batteries (`T1`, `T2`, AND `T3`)**:
  - `G1`: exact current-fact recall `>= 90%` (`>= 130/144` per seed)
  - `G2`: false additions `<= 2%` (`<= 11/576` per seed)
  - `G3`: actual false deletions `<= 2%` (`<= 8/432` per seed) AND raw `A->R <= 5%` (`<= 7/144`)
  - `G4`: live updates `>= 85%` (`>= 62/72`) AND live revocations `>= 85%` (`>= 62/72`)
  - `G5`: retrieval strictly beats `Arm 0a` on every seed AND reaches `>= 80%` of `Arm 4` ceiling on every seed, with hits at 2, 3, and 4 hops!
  - `G6`: strict causal invariance (0 prefix drift under suffix edits), scrambled-entity provenance, exact NLI sparsity check (zero NLI calls on non-proposed filler clauses!), and constant-abstainer null failure.
- **STRICT CONDITIONAL ESCALATION (`SHORT_GATE_PASS -> ESCALATE_512K`):**
  - **ONLY IF** at least one arm among `Arm Z0, Z1, Z1_ObjGuard, Z2` passes ALL `G1..G6` on **ALL 3 SEEDS** across **ALL THREE batteries (`T1`, `T2`, `T3`)** using ONLY its validation-locked cut (ZERO test cut substitution!):
    - Pick the top qualifying arm (pre-registered precedence: `Arm Z1_ObjGuard > Arm Z1 > Arm Z0 > Arm Z2`, and if `Arm Z0` also qualifies alongside `Arm Z1_ObjGuard`, run BOTH so we compare zero-shot vs calibrated at 512K!).
    - **IMMEDIATELY execute on the RTX 3080 (ZERO retuning on `OOD-58`, exact frozen weights & validation-locked cut!):**
      1. **`OOD-58` (`72` queries across `16K / 64K / 128K / 256K / 512K` or exact `ASTRA-58` `OOD-58` suite!):** Measure exact accuracy (historically **`0/72`** for both `#104` gates and `ASTRA-62`!) + full Layer A/B/C breakdown!
      2. **Constant-VRAM Long-Context Scaling (`16K -> 64K -> 256K -> 512K`):** Measure exact retrieval accuracy, NLI invocation count & fraction of clauses invoked, `tok/s`, peak allocated & reserved VRAM (`MiB`, proving flat `O(1)` memory vs context length!), and real NVML board power/energy (`mean W`, `J/correct`, `Wh`, with board-only disclaimer!).
  - **IF NO ARM PASSES ALL `G1..G6` ON 3/3 SEEDS ACROSS ALL OF `T1, T2, T3`:**
    - **STOP CLEANLY AT 16K** with verdict `SHORT_GATE_INFEASIBLE` (ZERO `OOD-58` evaluation, ZERO 512K run!). Diagnose exact minimal observed failures across `T1, T2, T3`!

### 5. Execution, GPU Guard, Verification & Deliverables
- Use `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`).
- Wrap ALL GPU execution via:
  `time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2400 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run67.py`
  (Init CUDA before `reset_peak_memory_stats`, collect real 5ms NVML board telemetry, flush `STAGE1_VERDICT.json` & `GPU_TEARDOWN.json` before exit, verify `memory_allocated()==0`, `memory_reserved()==0`, `nvidia-smi < 50 MiB`, `WEIGHTS=0`).
- Build CPU-only `verify_astra67.py` & `mutate_astra67.py` (`0` bare `assert`s across ALL local `.py` files, `>= 60` mutations, `100%` kill rate, `3x R4` byte-identical `-I -B` / `-I -O -B` / `-I -B -W error`, `0` stderr, `SHA256SUMS.txt` verified `RC=0`).
- Write complete report `ASTRA67_KERNELS103_SPARSE_NLI_GATE_REPORT.md` (with Layer A/B/C tables for `T1, T2, T3`, sparsity/call-count & latency telemetry, conditional `OOD-58` & `64K–512K` results if unlocked, NVML board-only telemetry, Law-4 novelty/scope tag, minimal counterexamples) + external-ready `KERNELS_103_FOLLOWUP_DRAFT.md` (zero internal IDs, zero em/en dashes, zero host paths, zero vendor names).
