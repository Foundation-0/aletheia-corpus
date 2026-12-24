# Astra Build 6 (`FRONTIER_OPEN_PROBLEM`): Hone Non-Language Latent Core × DeepMem Persistent Slots vs Tokenized Chain-of-Thought

VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: One condensed PR on Moissanite-Labs/hone (feat/non-language-latent-core-deepmem) building and rigorously benchmarking a compact non-language latent-state reasoning core equipped with DeepMem-style persistent addressable memory slots and non-erasable retention invariants against matched-parameter tokenized Chain-of-Thought and standard recurrent baselines across OOD hop depths (d=4..64) and adversarial distractor bursts, mapping both genuine wins and exact expressivity obstructions.
WHY_FRONTIER_ULTRA: Testing whether decoupling internal multi-hop computation from vocabulary-space token serialization (combining continuous/algebraic latent recurrence with structured persistent memory routing and adversarial-suffix retention invariants) truly beats matched-parameter tokenized chain-of-thought on OOD depth generalization, compute efficiency, and distractor resistance — and proving exact architectural failure modes where discrete scratchpads still win — requires deep ML systems, mechanistic reasoning, and experimental design rigor.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean certificates, zero standalone -certs repos, zero duplicate PRs; directly tests the core non-language reasoning engine hypothesis inside Moissanite-Labs/hone with matched-parameter controls, OOD depth stress tests, and falsifiable kill-gates.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/hone-latent-core` on fresh branch `feat/non-language-latent-core-deepmem` off `origin/main` (`Moissanite-Labs/hone`). Do NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/hone-v3` (`feat/hone-x-v3`, PR #11).
- **CPU-ONLY & TIGHT RAM (`< 1.5 GiB`):** Local RTX GPU has Xid 119 — set `CUDA_VISIBLE_DEVICES=""` on ALL commands and NEVER invoke CUDA! Keep peak RAM strictly `< 1.5 GiB` (compact matched-parameter PyTorch models ~25K–200K params running fast CPU training/evaluation via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, total test + study runtime `< 120s`).
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero internal workflow IDs (`LPI-*`/`SOP-*`/`HWI-*`/`P576`/`Track S*`), natural prose on PR/README/docs.
- **Inspect Existing Code First:** Inspect `README.md`, existing source directories, `pyproject.toml`, and `tests/` in `[REDACTED_SECRET:unix_home_path]/Projects/hone-latent-core` to integrate cleanly with `Moissanite-Labs/hone` conventions and CI.

## Core Scientific & Engineering Deliverables
1. **Four Matched-Parameter Architectures (Exact Parameter-Count & Compute Accounting):**
   Build four clean, modular, deterministic PyTorch CPU architectures matched within `<= 5%` parameter count (and reporting exact parameter counts, FLOPs/example, and wall-clock latency per example!):
   - **Arm 1 — Tokenized Chain-of-Thought (CoT) Transformer Baseline:** Standard causal Transformer trained to emit explicit intermediate discrete scratchpad tokens step-by-step before outputting the final answer.
   - **Arm 2 — Direct-Answer Transformer Baseline (No CoT, No Persistent Slots):** Same depth/width Transformer answering directly without intermediate reasoning steps.
   - **Arm 3 — Vanilla Latent-Recurrent Core (No Persistent Memory Slots):** Fixed-width hidden-state looped core iterating $T$ latent steps without vocabulary projection and without structured persistent slots.
   - **Arm 4 — Non-Language Latent Core + Persistent DeepMem Slots (Proposed):** Looped latent reasoning core operating purely in continuous/structured latent space (zero intermediate token projection!) coupled to a small fixed bank of **content-addressable persistent memory slots** with **explicit write-protected / non-erasable retention invariants** (preventing adversarial distractor suffixes from flushing earlier bound variables, directly inspired by finite-state non-erasability!).

2. **Three Compositional Multi-Hop Benchmark Suites (In-Distribution Training + Hard OOD Depth & Distractor Evaluation):**
   Train on short depths (`d in {2, 4, 6, 8}`) and evaluate BOTH in-distribution AND **strict out-of-distribution (OOD) generalization (`d in {16, 32, 64}`)** across multiple seeds (`>= 3` seeds) plus a **matched shuffled-label null control** (`chance` verification):
   - **Task A — Compositional Variable Binding & State Tracking Under Adversarial Distractor Bursts:** Bind key-value register assignments, inject long bursts of irrelevant/adversarial distractor updates (including suffix-erasure patterns), then query early bound registers and composed operations.
   - **Task B — Multi-Hop Directed Graph Pointer Chasing / Modular Path Composition (`d = 4..64`):** Follow multi-hop edges / affine-modular compositions across graphs without emitting intermediate text tokens.
   - **Task C — Hard Stress Test (Branching Tree / Stack-Depth Evaluation — Designed to Expose Obstructions!):** Nested arithmetic/boolean expression evaluation requiring unbounded/deep stack memory beyond fixed slot count `M`. Explicitly measure where the fixed-slot latent core **breaks down** compared to unbounded discrete CoT scratchpads!

3. **Falsifiable Kill-Gates & Honest Win-vs-Obstruction Accounting:**
   - **Gate 1 (OOD Depth & Distractor Win on Tasks A & B):** Does Arm 4 beat BOTH Arm 1 (CoT) and Arm 3 (Vanilla Latent) on OOD depth `d >= 16` or under adversarial distractors by `>= +10` percentage points while achieving `>= 2x` lower inference latency / token-generation cost than tokenized CoT?
   - **Gate 2 (Exact Obstruction Mapping on Task C):** Quantify the exact branching/stack depth $D^*$ where fixed-slot latent memory saturates and tokenized CoT overtakes it (strict Law-3/4 honesty — NEVER cherry-pick only winning tasks!).
   - **Gate 3 (`torch.compile` Cleanliness & Reproducibility):** Verify Arm 4 compiles cleanly with `0` graph breaks on CPU (`torch.compile(..., backend="inductor")` if supported cleanly on CPU, matching eager outputs `< 1e-5`) and passes exact deterministic seed replay.

4. **Verification & Condensed PR:**
   - Run all existing + new tests in 3 isolated modes (`CUDA_VISIBLE_DEVICES="" $HOME/.venvs/aletheia-gpu/bin/python3 -I -B -m pytest ...`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in library code).
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` (`PASS`, `0` secrets, `0` host paths, `WEIGHTS=0`).
   - Commit cleanly on `feat/non-language-latent-core-deepmem`, push to `origin`, and open **ONE condensed PR** on `Moissanite-Labs/hone`.

## Deliverable
- Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B6_NONLANG_LATENT_DEC12.md` containing: PR URL + commit SHA, exact parameter/FLOP/latency table across all 4 arms, 3-seed accuracy tables across Tasks A, B, C (ID vs OOD `d=16/32/64` + adversarial distractors + shuffled null), exact WIN vs OBSTRUCTION verdicts (including the Task C stack-depth crossover $D^*$!), and 3-mode + `audit-check` receipts.
