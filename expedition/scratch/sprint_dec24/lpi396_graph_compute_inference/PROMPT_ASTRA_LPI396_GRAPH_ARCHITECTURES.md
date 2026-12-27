# Task: Graph-Theoretic Architectures & The Missing 3rd Component for Compute and Inference (Formal Proofs + Matched-FLOP 3-Paradigm Race)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi396_graph_compute_inference/PRIOR_ART_AND_INTERPOSE.md` and the concise local findings:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/deliverable/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/deliverable/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_math_why_peel_braid/deliverable/FINDINGS.md`

Your mission is to be genuinely creative, mathematically rigorous, and brutally honest in exploring **how graph theory intersects with compute and inference** — testing BOTH (a) graph-theoretic alternatives to the 1D Tokenizer and dense $K_N$ Softmax Transformer, AND (b) the **Missing 3rd Component Hypothesis**: a dedicated graph-based co-processor that **complements** an existing Tokenizer + Transformer (including drop-in compatibility with frozen pretrained weights!).

Produce a complete, self-contained, formally + empirically verified package inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi396_graph_compute_inference/deliverable/`

## Hard Safety & Verification Rules
- **NEVER** run `pkill` or `killall` (sibling workers share this host).
- **NEVER** run `leanchecker --help` (loads full Mathlib and eats >14 GiB RAM).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, cap threads (`OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4`). Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if PyTorch/NumPy/SciPy is needed.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, `FINDINGS.md`, or `GRAPH_INFERENCE_ARCHITECTURE_REPORT.md`.
- ZERO bare `assert` statements in any `.py` file (use explicit `if not cond: raise ValueError(...)` checks).
- ZERO em-dashes (U+2014), ZERO internal codenames (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`), ZERO `/home/` or `shahid` paths, ZERO AI model/vendor/CLI names in any file inside `deliverable/`.
- Lean 4 (`leanprover/lean4:v4.37.1`) importing **ONLY `Init`** (ZERO Mathlib so `lake build` + `leanchecker --fresh` finish in seconds!). ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`. Verify `#print axioms` on EVERY named theorem, record in `lean_replay.txt`, and delete `.lake/` before sealing `SHA256SUMS`.
- Every Markdown deliverable must pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` with 0 failures!

## Part 1: Formal Mathematical Core (`lean/GraphInferenceFoundations.lean`, `Init`-only)
Formalize the exact algebraic separations AND obstructions that govern why/when graph operators beat 1D tokenization & dense nonnegative softmax (aim for >= 25 crisp, non-trivial Lean 4 theorems, zero `sorry`/custom axioms):
1. **Quotient-DAG / Grammar Compression vs. 1D Prefix-Free String Partitioning:** Exact combinatorial separation (logarithmic quotient-DAG size + shift/boundary invariance on nested/repeated structures vs boundary-split drift of greedy 1D pairwise merges), plus the exact 1-WL regular-graph obstruction ($C_6$ vs $K_3 \sqcup K_3$ witness).
2. **Kron Reduction / Schur-Complement Conservation:** Exact algebraic preservation of boundary quadratic form / effective resistance / Green's function under Schur elimination $L_{\mathrm{red}} = L_{BB} - L_{BI} L_{II}^{-1} L_{IB}$ and exact determinant telescoping.
3. **Nonnegative Markov Contraction vs. $O(d)$ Cellular Sheaf / Connection Laplacian & 2-Cell Triangle Holonomy:**
   - Dirichlet-energy contraction for nonnegative row-stochastic coupling;
   - Flatness-holonomy dichotomy for $O(d)$ orthogonal edge transport ($\ker \mathcal{L}_{\mathcal{F}}$ nontrivial iff trivial cycle holonomy; frustrated cycle induces a strict spectral gap);
   - Exact vertex-gauge invariance of 3-way triangle holonomy $T = \sum_{\Delta} \operatorname{Re}\operatorname{tr}(U_{wu}^* U_{vw} U_{uv})$ AND an explicit witness pair with identical 1-skeleton pairwise edge invariants yet distinct 2-skeleton triangle holonomy!
4. **Coupled 2-Component vs. 3-Component Separation (Mathematical Bedrock of the Missing 3rd Component):** Exact operator/rank/cycle separation showing when coupling an exact mutable quotient/holonomy/Kron co-operator alongside a bounded-rank or nonnegative kernel breaks a provable obstruction, paired with an explicit negative witness where unstructured inputs yield ZERO advantage!

## Part 2: Creative Multi-Source Architecture Design & Matched-FLOP 3-Paradigm Race (`run_experiments.py`, `results.json`)
Be genuinely creative and flexible — explore multi-source braids across our verified primitives (Quotient-DAG / E-graph canonicalization, Kron/Schur multiscale coarsening, Cayley/Ramanujan expander sparse routing, second-sound damped-wave / hybrid `loxo-rel` propagation, $O(d)$ sheaf transport + 2-cell triangle holonomy, Hodge 1-form edge-flow decomposition, tropical/min-plus factor-graph contraction, and reconfigurable frozen-bank wiring) AND test for **destructive interference** (ablating components to drop anything that hurts or fails to earn its FLOPs!).

Race **ALL THREE PARADIGMS** head-to-head across **8 paired CPU seeds** at **matched total FLOPs and matched parameter budget** (counting graph construction, routing, and co-processor costs honestly!):
- **Paradigm I (Baseline):**
  - `I_bpe_rope_tf`: Standard greedy 1D BPE-style subword tokenizer + dense RoPE Transformer.
  - `I_byte_rope_tf`: Byte-level dense RoPE Transformer (controls for BPE boundary artifacts).
- **Paradigm II (Full Graph Replacement — creative braids!):**
  - `II_qdag_kron_sheaf_exp`: Streaming Quotient-DAG + Kron-coarse front-end feeding a braided **Cayley/Ramanujan Expander + $O(d)$ Sheaf Connection + 2-Cell Holonomy + Second-Sound Hybrid** graph compute engine (no BPE, no dense $K_N$ softmax!).
  - `II_hodge_tropical_braid`: A genuinely distinct creative braid (e.g., **Hodge 1-Form Edge-Flow + Tropical/Min-Plus Factor-Graph + Kron Highway** — or another superior graph braid you discover and motivate from Part 1!).
- **Paradigm III (THE MISSING 3RD COMPONENT — Complementing Tokenizer + Transformer!):**
  - `IIIa_tf_plus_egraph_mem`: Standard Tokenizer + Standard RoPE Transformer **+ Live Quotient/E-Graph Relational Memory Workspace** (typed graph deltas + compressed Kron readout alongside KV cache).
  - `IIIb_tf_plus_sheaf_coproc`: Standard Tokenizer + Standard RoPE Transformer **+ Parallel $O(d)$ Sheaf & 2-Cell Holonomy Consistency Co-Processor** coupled via a narrow cross-layer bridge.
  - `IIIc_frozen_tf_plus_graph_bridge`: **FROZEN pretrained RoPE Transformer weights** (SHA-256 hashed to prove ZERO weight edits!) upgraded strictly by bolting on the **3rd Graph Component** (Kron coarse highway + live quotient/sheaf residual bridge) — testing whether a 3rd graph component can unlock existing pretrained Transformers without retraining!
- **Destructive-Interference / Braid Ablation:** Test pairwise/component removals on the winning candidate(s) so we know WHICH components actually synergize vs clash!

### Brutal 4-Task Evaluation & Kill-Gate Suite (All 8 Seeds, Held-Out OOD + Honest Negative Control)
1. **T1 — Arithmetic, Boundary-Shift & Structural-Edit OOD:** Digit/expression evaluation and variable-renaming/whitespace-shift perturbations (tests 1D BPE fragility vs Quotient-DAG & 3rd-component E-graph!).
2. **T2 — Signed-Cycle Parity & 3-Way Relational Holonomy OOD:** Balanced vs frustrated cycle detection and 3-way composition invariants where pairwise edge scores tie (tests nonnegative softmax / 1-WL blindness vs $O(d)$ Sheaf + 2-Cell Holonomy!).
3. **T3 — Long-Range Variable Binding & Multi-Hop Associative Recall (2×–4× OOD length extrapolation):** Tests KV/Hankel-rank wall vs Kron coarse highway + Live E-Graph workspace + hybrid damped-wave routing!
4. **T4 — Unstructured Dense-Mixing / Noisy Associative Control (HONEST NEGATIVE CONTROL / KILL GATE!):** Unstructured random-feature lookup with zero reusable DAG/cycle/low-treewidth structure — tests where graph components MUST NOT pretend to win (and measures honest overhead!).

Report full **Pareto curves** (OOD accuracy, exact FLOPs/ops including graph & co-processor overhead, parameter counts, latency/memory proxies — NO composite score!), exact two-sided paired sign tests + Holm-Bonferroni correction across the full comparison family (`seeds = unit of inference`), and explicit **KILL-GATE VERDICTS** (`SURVIVED` / `PARTIAL` / `FALSIFIED`) for every paradigm and braid!

## Part 3: Exact Oracle, Report & Sealing
- `verify_exact_oracle.py`: verifies (a) zero bare `assert`s in all `.py` files, (b) frozen weight SHA-256 invariance in `IIIc`, (c) exact-$\mathbb{Q}$ witnesses for all Part 1 theorems (quotient-DAG separation, 1-WL $C_6$ vs $K_3\sqcup K_3$, Kron resistance/determinant invariance, $O(d)$ sheaf flatness vs frustration gap, triangle holonomy gauge invariance & 1-skeleton vs 2-skeleton separation), (d) full `results.json` integrity, matched-budget accounting, and exact paired sign-test + Holm recomputation. Must pass byte-identically across `-I -B`, `-I -O -B`, `-I -B -W error` (save to `oracle_replay.txt`).
- Write `README.md`, `FINDINGS.md` (`<= 35` lines), and `GRAPH_INFERENCE_ARCHITECTURE_REPORT.md` in crisp direct Raz voice (`apros`, Law-4 N0 honest prior-art citations to BLT/MegaByte/Exphormer/Neural Sheaf Diffusion/MPSN/Graphormer, explicit scope & honest reporting of failures/regressions).
- Confirm `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` exits 0 (0 failures) on ALL Markdown files.
- Generate sorted `SHA256SUMS` covering all files in `deliverable/` except itself (no `.lake/`/`__pycache__/`), verify `sha256sum -c SHA256SUMS` exit 0, and return a concise completion summary.
