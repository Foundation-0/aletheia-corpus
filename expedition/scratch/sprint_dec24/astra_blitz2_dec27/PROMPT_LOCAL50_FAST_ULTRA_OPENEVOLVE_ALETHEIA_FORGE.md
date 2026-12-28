# Task: Excavate `algorithmicsuperintelligence/openevolve` & Fold Its Best Mechanisms into an Exact-Oracle Aletheia Discovery Engine (`LOCAL50_FAST_ULTRA`)

You are a frontier evolutionary-systems, C++17/Python engineering, and Lean 4.37.1 verification architect running on CPU (`CUDA_VISIBLE_DEVICES=""` — local GPU is PAUSED!) in **FAST ULTRA** blitz mode.

## Workspace & Hard Constraints
- Confine ALL writes strictly inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/`
- Clean shippable tree at `.../local50_fast_ultra_openevolve_forge/deliverable/`
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`, ZERO external LLM API calls during tests/benchmarks (deterministic local/exact mutation + verification!).**
- **Lean 4.37.1:** `import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms; verify via `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`.
- **External Writing (`apros`):** Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` on ALL markdown files inside `deliverable/` (zero internal IDs like `LOCAL50`/`LPI-`/`SOP-`/`sprint_dec24`/`aletheia`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, zero `/home/` paths, zero model/vendor/CLI names, zero em dashes, zero lowercase internal workspace slugs!). Run `verify_apros_gate.py <md> --dupes --strict` (`0` failures, `0` warnings).

## Mission & Concrete Deliverables
1. **Deep Architectural Excavation of `algorithmicsuperintelligence/openevolve` (SOP-9 & SOP-10):**
   - Shallow-clone (into a temporary subdir inside your workspace, then remove before sealing `deliverable/`) and inspect the full codebase, branches, and open PRs of `https://github.com/algorithmicsuperintelligence/openevolve`.
   - Extract EVERY genuinely load-bearing algorithmic mechanism (strip hype/boilerplate!):
     - Multi-island MAP-Elites quality-diversity archive (feature binning, island migration ring, elite sampling vs exploration ratio, diversity preservation).
     - Cascade evaluation pipeline (cheap fast kill-gate -> medium check -> full expensive evaluation, avoiding wasted compute on broken candidates).
     - Artifact side-channel feedback (feeding exact error traces, failure counterexamples, and bottleneck diagnostics back into the next mutation prompt/operator!).
     - Diff-based targeted code patching vs full-rewrite mutation, checkpoint/resume reproducibility, and process-isolated evaluation timeouts.
   - Identify **what OpenEvolve is MISSING for rigorous science/math/ML engineering** (no exact-$\mathbb{Q}$/Lean zero-axiom gate, no matched-null anti-overfitting gate, no held-out out-of-sample split guard against reward hacking, no tamper-proof SHA-256 provenance chain!).
2. **Build Our Folded Engine: `CascadeElites` (Exact-Oracle MAP-Elites + Artifact-Feedback Evolutionary Forge):**
   - Build a clean, standalone, production-grade **Python + C++17 accelerated** library ready to fold directly into our discovery & Model Forge stack:
     - **Multi-Island MAP-Elites Archive** with exact rational/integer score & feature-descriptor tie-breaking, deterministic seeded replay, and island migration.
     - **4-Stage Fail-Fast Verification Cascade:** Stage 0 syntax/invariant guard -> Stage 1 fast exact-algebraic / proxy filter -> Stage 2 full benchmark + held-out OOD split -> Stage 3 exact certificate / Lean / tamper check (rejecting reward-hacking candidates that pass Stage 1 but fail held-out Stage 2!).
     - **Structured Counterexample / Obstruction Feedback Channel:** Every rejected or suboptimal candidate attaches an exact minimal counterexample/diagnostic object (not just a scalar score!) that steers the next mutation operator (e.g., worst-error weight channel, shortest logical error word, or highest-conflict memory bank!).
     - **Pluggable Mutator Interface:** Clean interface supporting BOTH deterministic C++/Python structural mutators (zero LLM cost, runs thousands of evals/sec!) AND external CLI LLM diff-mutators (configured via clean adapter spec — mocked deterministically in unit tests with zero network calls!).
3. **Live CPU Validation Across 2 Real High-Value Domains (`>= 10` Seeds vs Baselines!):**
   - **Domain A — Quantization Codebook & Rotation Evolution (`SphereMap` / `W80`-style 4-bit & 3-bit spherical/product codebooks on heavy-tail synthetic weight matrices):** Prove `CascadeElites` (MAP-Elites + Cascade + Counterexample-guided mutation) beats BOTH random search and single-chain hill-climbing at equal compute budget on **held-out** test matrices (`>= 10` seeds), AND quantify exact compute saved by Stage-1 cascade pruning!
   - **Domain B — Discrete Algebraic Search (qLDPC pair-partition / cyclic support search OR MatMul addition-chain CSE optimization):** Prove `CascadeElites` discovers strictly stronger verified circuits/codes than matched-budget single-chain local search while preserving diversity across multiple niches (no premature collapse!).
   - Include a **reward-hacking falsifier test** proving Stage-2 held-out gating catches and quarantines overfit candidates that fool Stage-1!
4. **Zero-Axiom Lean 4.37.1 Formalization (`import Init` Only, `leanchecker --fresh` PASS!):**
   - Prove: (1) **MAP-Elites Monotone Niche Improvement Theorem** (archive best fitness per cell and global Pareto frontier never regress under insertions and island migrations), (2) **Cascade Soundness Theorem** (every candidate accepted by the 4-stage cascade satisfies ALL Stage 0..3 invariants, and early rejection at Stage $k$ strictly preserves exact acceptance set whenever Stage $k$ is a necessary condition!), (3) **Exact Finite Counterexample Theorem** showing that dropping Stage-2 held-out verification permits reward-hacked regression.
5. **Direct Integration Guide (`FOLD_INTO_SYSTEM_GUIDE.md`):**
   - Concrete, minimal-diff integration blueprint showing exactly how to plug `CascadeElites` into our Model Forge (`SphereMap v4`), `math0-forge`, and external-CLI evolution workflows (using clean public names, zero internal IDs!).

## Packaging & Receipt
- Self-contained `deliverable/` with `README.md`, `OPENEVOLVE_ANALYSIS.md`, `FOLD_INTO_SYSTEM_GUIDE.md`, `src/` (`python/`, `cpp/`), `lean/`, `tests/` (including ASan/UBSan + tamper tests!), `results/`, `reproduce.sh`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK, zero temp clones/junk/`__pycache__`).
- Write a crisp `<= 35 line` receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/ASTRA_LOCAL50_FAST_ULTRA_RECEIPT.md`
  with exact OpenEvolve mechanism audit, Domain A & B multi-seed speedup/quality gains, cascade pruning savings, Lean theorem count + `--fresh` status, `SHA256SUMS` count + digest, and strict `apros` gate result.
