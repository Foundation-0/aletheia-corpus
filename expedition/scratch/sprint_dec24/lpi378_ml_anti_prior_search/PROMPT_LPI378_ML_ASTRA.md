# LPI-378 Track 1 (ML): Blind-Primitive Anti-Prior Search Over Local Equilibrium & Phase Update Rules

You are executing **Track 1 (ML)** of the Anti-Prior Discovery Program: circumventing shared human/LLM invisible assumptions in machine learning by removing textbook ML paradigms from the inner search loop.

## Core Scientific Objective
Humans and frontier models share deep zero-gradient defaults baked into ML training corpora:
1. Global synchronous error backpropagation (weight transport + separate forward/backward passes).
2. Stateless feed-forward layer ticks (no local equilibrium settling or phase-coupled dynamics).
3. Continuous floating-point inner products as the sole primitive (ignoring exact low-bit, sign, threshold, phase-lag, and integer-equilibrium primitives).
4. Global scalar loss driving all parameters simultaneously (instead of local mismatch/equilibrium/homeostatic rules).

Your mission is **NOT** to prompt yourself into "inventing" a buzzword optimizer. Your mission is to **remove yourself from the inner hypothesis loop**: build a fast, deterministic, **representation-blind program-synthesis / MAP-Elites / evolutionary search engine** (`C++17` + exact Python harness) over **raw unlabeled local update-rule primitives**, let the neutral out-of-sample oracle select alien survivors, and ONLY THEN decode, analyze, steelman, and formally prove why the winning alien rule works OR what exact minimal obstruction blocks classical local rules.

## Strict Experimental Protocol
1. **Blind-Primitive Search Engine (`src/blind_search.cpp` or fast deterministic search):**
   - Construct an unlabeled expression/circuit grammar over local node/edge variables (local pre/post states, delayed/phase-shifted states, local equilibrium residuals, sign/threshold/clamp/integer-quantized ops, asymmetric forward/feedback couplings, bounded local memory registers).
   - **FORBIDDEN inside search grammar:** Do NOT hard-code named textbook rules ("backprop", "Adam", "RMSProp", "Equilibrium Propagation", "softmax attention") as templates.
   - Maintain a MAP-Elites / Pareto archive across accuracy, low-bit robustness, OOD generalization, and update-rule complexity.
2. **Neutral Multi-Task Held-Out Benchmark Suite (strict out-of-sample seeds, matched parameter & compute budgets):**
   Compare top blind-synthesized alien rules against (i) Synchronous Backprop (SGD + Adam), (ii) Equilibrium Propagation / Contrastive Hebbian baseline, (iii) Feedback Alignment baseline, and (iv) **Matched Nulls** (random grammar rules + scrambled-sign/permuted-coupling controls) across 4 tasks:
   - **T1:** Non-linear multi-layer composition / parity / modular arithmetic (`XOR-chain` or `mod-p` composition).
   - **T2:** Stateful sequence memory with **out-of-distribution length extrapolation** (e.g., train length `L=8`, held-out test `L=16, 32`).
   - **T3:** **Extreme low-bit (1-bit / 2-bit / 4-bit quantized weights & activations) training & inference stress test**, where standard float backprop degrades or hits quantization cliffs.
   - **T4:** **Asynchronous / noisy local updates** (30%-50% random update drops or 1-bit sign-only feedback perturbation).
   - Run **strictly on CPU** (`CUDA_VISIBLE_DEVICES=""`, cap worker threads `<= 4` to respect host resource limits).
3. **Honest Outcome Classification (Zero Theater!):**
   - **Outcome A (Alien Survivor Wins):** An unlabeled blind-discovered rule strictly outperforms Backprop and/or Equilibrium Propagation on at least one held-out axis (e.g., low-bit quantization resilience, OOD length generalization, or asynchronous noise stability) under exact matched budgets across multiple held-out seeds (`>= 5` seeds), AND you decode its exact closed-form operator.
   - **Outcome B (Sharp Minimal Obstruction):** If no purely local equilibrium rule beats Backprop globally, isolate the **exact quantitative boundary and minimal missing primitive** (e.g. exact 1-bit feedback alignment angle, phase-lag asymmetry, or non-gradient curl coupling) whose deletion forces a sharp failure bound and whose restoration breaks the wall — verified with minimal counterexamples!
4. **Independent Exact-Q Oracle + Lean 4 Machine-Checked Proof:**
   - Write an independent zero-shared-code exact-rational / exact-integer verification script (`deliverable/verify_exact_q.py`) checking the decoded alien update rule's fixed points, Lyapunov/contraction or obstruction inequalities, and quantization invariance with `fractions.Fraction` / `int`.
   - Formalize the core stability, convergence, quantization-invariance, or minimal-obstruction theorem(s) in **Lean 4** (`deliverable/lean/AntiPriorMLRule.lean` — inspect local Lean toolchain via `which lean lake leanchecker` and match the installed Lean version cleanly!).
   - Must pass `lake build` AND `leanchecker --fresh` with **ZERO `sorry`**, ZERO `native_decide`, ZERO `Float`, ZERO `#eval`/`#reduce`, and ZERO `Classical.choice` leakage in theorem statements/proofs.
5. **Recursive Why-Peel (`T1-T4` False-Bedrock Sieve):**
   - Write `deliverable/WHY_PEEL_AND_THEOREMS.md` explicitly identifying WHICH exact invisible ML assumption was broken or exposed, applying the 4-test false-bedrock sieve (empirical surprise, hidden basis/prior assumption, boundary counterexample, certified bedrock stopping point).

## Deliverables Required in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_ml_anti_prior_search/deliverable/`
- `FINDINGS.md` (`<= 40 lines`: exact claim, verdict `OUTCOME_A` / `OUTCOME_B`, verbatim equations, held-out multi-seed numbers vs baselines & matched nulls, Lean theorem count, `file:line` anchors)
- `README.md` (clean public-ready documentation; ZERO `/home/` paths, ZERO internal IDs like `LPI-*`/`Track S*`/`SOP-*`, ZERO model/vendor/CLI names, ZERO em-dashes U+2014)
- `WHY_PEEL_AND_THEOREMS.md`
- `src/` (C++17 blind search + Python benchmark & baselines)
- `run_all.py` (deterministic replay reproducing key results & exact-Q checks; must pass 3-mode parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, zero bare `assert`)
- `verify_exact_q.py` (zero-shared-code exact rational/integer oracle)
- `lean/` (complete Lean 4 project with `AntiPriorMLRule.lean` passing `lake build` & `leanchecker --fresh`)
- `results.json` (complete multi-seed raw metrics, baselines, nulls, and decoded alien rule expressions)
- `SHA256SUMS` (covering all deliverable source/doc/result files — NO compiled binaries, NO `.lake/` build caches, NO `__pycache__/`; verify `sha256sum -c SHA256SUMS` exits `0`).
