# Task: Graph-Conditioned Intelligence & Reconfigurable Inference Pilot (Weft-Loom Issue #61)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/issue61.json`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/closure_causal_capacity.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/PR61_EXCAVATION.md` in full before designing or running anything.

Your goal is to execute the complete CPU-first first-stage research program specified in `Moissanite-Labs/weft-loom` Issue #61 — rigorously, adversarially, with zero shortcuts, zero hype, and full formal + exact-oracle verification.

## Hard Safety & Verification Rules
- **NEVER** run `pkill` or `killall`.
- **NEVER** run `leanchecker --help` (loads full Mathlib and eats >14 GiB RAM).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, cap threads (`OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4`).
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, `FINDINGS.md`, `DESIGN_NOTE.md`, or the final report.
- ZERO bare `assert` statements in any `.py` file (use explicit `if not cond: raise ValueError(...)` checks so `-O` parity is genuine).
- ZERO em-dashes (U+2014), ZERO internal codenames (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`), ZERO `/home/` or `shahid` paths, ZERO AI model/vendor/CLI names in any file inside `deliverable/`.
- Use Lean 4 (`leanprover/lean4:v4.37.1`) importing ONLY `Init` (no Mathlib) so `lake build` and `leanchecker --fresh` run fast (<60s) and from first principles, with ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`, plus explicit `#print axioms` verification on EVERY named theorem!
- Every Markdown deliverable must pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` with 0 failures!

## Required Deliverable Package (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/deliverable/`)

### 1. Design Note & Frozen Preregistration (`DESIGN_NOTE.md`, `PREREGISTRATION.json`)
- Explicitly capture Issue #61's 4 isolated arms (A: graph-native exact; B: neural policy + exact checker; C: graph as context/wiring over a frozen hashed operator bank; D: mathematical structure extending `closure-causal-capacity.md` rather than repeating it).
- Freeze all hypotheses (H1–H7), matched-budget constraints (operator calls, FLOPs, learned parameter count, training examples, controller search budget, tool access), held-out compositional split definitions, exact kill gates (especially the primary falsifier: rewiring with identical frozen weights MUST beat matched fixed/random graphs on held-out compositional accuracy or resource efficiency, and must survive retrieval-matched controls), and SHA-256 hash of `PREREGISTRATION.json` BEFORE running the pilot.

### 2. Minimal CPU Reference Interpreter & Typed Graph Engine (`graph_interpreter.py`)
- Explicit typed ports, shape/type checks, directed hyperedge / DAG execution semantics, bounded recurrence with verified halting check.
- **Frozen, SHA-256-hashed operator bank** (`bank_sha256` verified before and after every arm to prove weights never changed in frozen arms!).
- Deterministic execution log (every operator call, port values, graph metadata size, controller cost, verification cost, wall time / exact op count).
- Independent exact checker (for Arms A & B: rejects invalid deductions; neural confidence is never accepted as proof).
- Positive and negative test fixtures (including type mismatch, cycle/non-halting rejection, hash-tamper rejection, invalid deduction rejection, adversarial data-dependent cut witness).

### 3. Complete 9-Arm Matched Ablation Pilot (`run_pilot.py`, `results.json`)
Execute on CPU across **8 paired seeds** (exceeding the >= 5 seed floor!) on finite reproducible compositional tasks covering:
  - **Task Suite 1 (Held-out compositional arithmetic & rule rewriting):** trained on primitive/short combinations, evaluated OOD on unseen operator combinations, longer chains, different graph shapes, and irrelevant/misleading premises.
  - **Task Suite 2 (Adversarial data-dependent cut & 3-way synergistic interaction):** tasks where (a) every static/predetermined cut fails on worst-case inputs while task-conditioned routing succeeds, and (b) equal pairwise edge energies hide different 3-way composition terms (testing the Paper 2 triangle holonomy analogue honestly — do NOT assert the arithmetic identity transfers automatically; measure whether joint ablation shows genuine 3-way interaction vs pairwise!).
  - **Task Suite 3 (Two-timescale sequential retention / skill memory):** sequential task stream comparing transient vs persisted reusable circuits against weight-only adaptation and fixed topology.

Run ALL **9 matched ablation arms** from Issue #61:
  1. `fixed_frozen`: fixed graph + frozen hashed operator bank
  2. `random_frozen`: random valid graph + same frozen hashed bank
  3. `oracle_frozen`: oracle task graph + same frozen hashed bank (explicitly labeled upper feasibility reference ONLY, never learned performance!)
  4. `learned_rewire_frozen`: learned task-conditioned graph controller + identical frozen hashed bank
  5. `graph_only_exact`: Arm A graph-native exact rules/search + impossibility certificates (no neural model)
  6. `neural_policy_checker`: Arm B neural policy + graph search + independent exact checker (certified rule accumulation without weight edits)
  7. `retrieval_matched`: retrieval-only baseline with equivalent prior facts/context (strict kill gate for H2!)
  8. `fixed_extra_budget`: fixed topology with matched additional parameter/training budget equal to the graph controller
  9. `topology_plus_adapt`: 2×2 comparison adding controlled weight adaptation to topology (comparing fixed+frozen, fixed+adapt, rewire+frozen, rewire+adapt!)

Report **Pareto curves** (exact-answer accuracy, valid-certificate rate, OOD generalization, sequential retention, exact operator calls / FLOPs / controller+verifier overhead) — **NO composite score**! Run exact two-sided paired sign tests + Holm-Bonferroni correction across the full comparison family (`seeds = unit of inference`), AND honestly apply EVERY kill gate (clearly labeling what PASSED, what FAILED, and what stays FEASIBILITY-ONLY).

### 4. Arm D: Extending `closure-causal-capacity.md` — Strength-Aware Cuts, Multi-Task Switching & 3-Way Obstructions (`lean/GraphCapacityObstructions.lean`, `verify_exact_oracle.py`)
Do NOT repeat Menger's theorem from `closure-causal-capacity.md` — **EXTEND it** to solve its exact open problems:
- **Strength-aware / gain-thresholded cut bound (solving why demand=5 failed C3 and needed width 8, and why pruning broke the bar at capacity 8):** Prove exact algebraic/singular-value bottleneck inequalities showing how minimum cut weighted by operator gain / condition-number floor forces excess width whenever edge gains are bounded or attenuated, plus exact rational/small-graph witnesses where unweighted vertex min-cut = 8 yet gain-thresholded capacity < 5!
- **Multi-task switching capacity bound (solving why 2 skills with demand 5 each needed width 12-16):** Prove an exact algebraic lower bound on shared-bank bottleneck width when multiplexing $K$ target maps without weight edits vs with edge-selection switching, with exact small-graph witnesses showing strict separation between static capacity and switched capacity!
- **Marginal rank gain $\Delta r = \mathrm{rank}([A_S; A_e]) - \mathrm{rank}(A_S)$:** Prove exact submodularity ($\Delta r(e \mid S) \ge \Delta r(e \mid T)$ for $S \subseteq T$) AND construct exact small-graph witnesses for (a) where greedy marginal rank gain achieves the exact cut optimum, and (b) an adversarial synergistic triple where individual marginal gains tie or mislead while joint 3-way composition separates (extending the Paper 2 triangle holonomy obstruction to operator circuits!).
- Formalize the core discrete/algebraic theorems in `lean/GraphCapacityObstructions.lean` (`Init`-only, zero `sorry`/custom axioms, `lake build` + `leanchecker --fresh` + `#print axioms` on every named theorem, recorded in `lean_replay.txt`, then remove `.lake/` cache before sealing `SHA256SUMS`!).

### 5. Exact Oracle Verification, Report & Sealing
- `verify_exact_oracle.py`: verifies (a) frozen bank hash invariance across all frozen arms, (b) all positive/negative interpreter fixtures, (c) exact small-graph cut/rank/switching/holonomy witnesses, (d) full `results.json` integrity + exact paired sign tests & Holm correction, (e) zero bare `assert`s in all `.py` files. Must pass byte-identically across all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, with `CUDA_VISIBLE_DEVICES=""`). Save replay transcript to `oracle_replay.txt`.
- Write `README.md`, `FINDINGS.md` (`<=35L`), `DESIGN_NOTE.md`, and `GRAPH_CONDITIONED_INFERENCE_REPORT.md` in clean direct Raz voice (`apros`), with Law-4 honesty (explicit N0 prior-art comparison against Neural Module Networks, Routing Networks, PathNet, CLRS/Neural Execution, IPA-GNN, plus explicit scoping of what is synthetic CPU pilot vs open for real-model Weft integration).
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on ALL Markdown files -> MUST exit 0 with 0 failures!
- Generate sorted `SHA256SUMS` covering every file in `deliverable/` except `SHA256SUMS` (and no `.lake/`/`__pycache__/`), verify `sha256sum -c SHA256SUMS` exits 0, and end with a concise summary receipt.
