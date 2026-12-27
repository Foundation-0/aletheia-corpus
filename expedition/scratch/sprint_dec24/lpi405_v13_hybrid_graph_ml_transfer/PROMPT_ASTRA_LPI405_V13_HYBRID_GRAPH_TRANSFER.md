# Stage-2 ML & Hybrid Architecture Transfer Study: Deterministic Algebraic Fibers Beside Mixing Neural Layers, Non-Abelian H^1 Holonomy Auditing, and Exact Interface Width Cliffs

## Mission & Read-Only Stage-1 Pure-Math Source
Read the verified Stage-1 pure-mathematics deliverable (READ-ONLY — do NOT modify any file inside it!):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v13_stochastic_algebraic_coupling/deliverable/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v13_stochastic_algebraic_coupling/deliverable/STOCHASTIC_ALGEBRAIC_COUPLING_REPORT.md` (or main report file in that directory — inspect `ls` first)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v13_stochastic_algebraic_coupling/deliverable/lean/` (for exact verified operator definitions, Dobrushin/SplitStream/Holonomy/Packing/Interface theorems, and rational witnesses)

Now design, preregister (SHA-256 BEFORE running sweeps!), formalize (`Init`-only Lean 4.37.1, reusing/extending Stage-1's core modules cleanly plus new transfer theorems in `Transfer.lean`), execute, and honestly test the **Stage-2 ML & Hybrid Sequence-Model Transfer** of those exact stochastic-algebraic coupling laws to neural sequence models augmented with a deterministic graph/algebraic sidecar layer.

Be strictly adversarial and honest: test BOTH where the deterministic side-by-side algebraic fiber, non-abelian $H^1$ holonomy auditor, and exact interface width bound genuinely dominate soft probabilistic baselines under matched budgets, AND where real ML conditions break or bypass the Stage-1 theorem (corrupted upstream symbol extraction causing permanent fiber phase-slip, noisy soft relations where hard $H^1$ rejection discards signal, and $\delta$-tolerant randomized hashing bypassing the zero-error $2^k$ communication wall!). Never spin a negative, reversal, or tie into a win.

## Three Exact Transfer Pillars (16 Paired Seeds, SHA-256 Preregistered Primary Holm Family)

### Pillar 1 — Series vs Side-by-Side Product Algebraic Fibers Under Mixing Neural Layers (`Dobrushin` + `Boundary` + `SplitStream`)
- Transfer Stage-1's Dobrushin contraction (`<= alpha^L`, sharp witness flip rate `1/10`, 6 steps -> `(4/5)^6 = 4096/15625`), minimum readout error `>= 1 - alpha^L`, exact boundary (`n(n-1)/2` power still has `alpha = 1`), series strict loss (`SplitStream` L99), and side-by-side product zero drift + quiet-guard exact marginal preservation (`SplitStream` L218/L279/L373) to **long-horizon exact state tracking beside a probabilistic next-token / Markov language trunk** (abelian $\mathbb{Z}_2$/$\mathbb{Z}_3$ AND non-abelian $S_3$ group actions):
  - Compare 4 matched architectures across 16 paired seeds:
    1. Pure mixing probabilistic sequence model (soft attention / stochastic transition trunk with Dobrushin $\alpha < 1$),
    2. **Series-coupled deterministic bottleneck** (probabilistic trunk -> discrete step -> probabilistic trunk; tests whether series coupling suffers strict geometric loss every step),
    3. **Side-by-side product deterministic fiber with quiet guard** (parallel exact permutation fiber + quiet-gated probabilistic trunk; tests zero-drift exactness across arbitrary depth $L$, entry-by-entry free marginal match, and $\alpha^m$ fade of post-perturbation cross-stream interference),
    4. **Adversarial Stress Arm (Noisy Upstream Parser / Extraction Flip Rate $\epsilon > 0$):** inject non-zero symbol-extraction errors before the deterministic fiber and compare rigid side-by-side product tracking against soft Bayesian/HMM filtering and majority-smoothed tracking. Test honestly whether upstream extraction noise flips the advantage against the unguarded deterministic fiber!

### Pillar 2 — Non-Abelian ($S_3$) & Abelian $H^1$ Cycle-Holonomy Consistency Layer + LP Fractional Frustration Bounds (`Holonomy` + `Packing`)
- Transfer Stage-1's exact potential-iff-trivial-cycles criterion (`Holonomy` L260/L351), $\le n$-step contradiction witness length (tight on an $n$-cycle, L385/L434), edge-disjoint frustrated cycle bound (`Packing` L50/L158), and LP fractional-weight tightening (odd $K_4$: disjoint `1` -> half-weights `2` = exact min; odd $K_5$: weights `10/3` vs exact min `4`, L221) to a **deterministic graph-consistency layer auditing relational claims emitted by a probabilistic model**:
  - Test on clean discrete AND noisy probabilistic relational graphs over $\mathbb{Z}_2$ and non-abelian $S_3$ (including $K_4$, $K_5$, and multi-hop relational chains with planted contradictions).
  - Compare 4 matched relational heads across 16 paired seeds:
    1. Soft probabilistic attention / message-passing scorer (trained/matched continuous baseline),
    2. Greedy edge-disjoint frustrated-cycle lower bounder,
    3. **Exact $H^1$ spanning-tree holonomy auditor + fractional LP frustration certifier** (emitting exact $\le n$-step contradiction witnesses and tight lower bounds),
    4. Exact small-graph ground-truth solver (oracle ceiling).
  - **Adversarial Stress Arm (Soft/Noisy Edge Observations):** when input edge labels carry graded confidence scores / noise rather than exact discrete symbols, test honestly whether hard $H^1$ rejection underperforms calibrated probabilistic belief propagation / soft attention on downstream ranking or partial-recovery accuracy!

### Pillar 3 — Exact Zero-Error Interface Communication Cliff (`2^k`) vs Bounded-Error Randomized Hashing (`Interface`)
- Transfer Stage-1's one-way and two-way zero-error lower bounds (`Interface` L36/L93/L224/L263/L319/L395: fewer messages than distinct rows must fail even with two-sided randomness; equality & disjointness need exact $2^k$ one-way messages; connectivity on $k+2$ vertices needs $\ge 2^k$) to the **latent interface width between a probabilistic neural encoder and a deterministic graph/memory layer**:
  - Test exact zero-error recovery across bottleneck widths $M < 2^k$ vs $M = 2^k$ on equality, disjointness, and $(k+2)$-vertex graph connectivity across 16 paired seeds:
    1. Sub-threshold bottleneck ($M < 2^k$, both deterministic and two-sided randomized encodings — verifying Stage-1's zero-error impossibility cliff holds with zero exceptions),
    2. **Exact structured width-matched discrete interface** ($M = 2^k$, crossing Stage-1's wall to achieve 100% zero-error exactness),
    3. **Bounded-Error Stress Arm (Randomized Fingerprinting / Hashing at $O(\log(1/\delta))$ bits):** explicitly test Stage-1's own documented boundary ("the interface bounds are for zero error only") — when small error tolerance $\delta > 0$ is permitted (e.g. `1%` or `0.1%`), compare exact $2^k$-state interfaces against compact randomized polynomial/XOR hashes on both error rate and interface bit-width!

## Strict Engineering, Verification & Hygiene Requirements
1. **Directories:**
   - Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi405_v13_hybrid_graph_ml_transfer/`
   - Seal final clean deliverable in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi405_v13_hybrid_graph_ml_transfer/deliverable/`
2. **Environment Constraints:**
   - Export on every shell command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4`
   - NEVER run `pkill`, `killall`, or `leanchecker --help`.
   - Use pure Python standard library (`fractions.Fraction`, `math`, `csv`, `json`, `hashlib`, etc.) for all scripts so 3-mode parity runs cleanly on system `python3` with zero external package fragility.
3. **Preregistration & Statistical Discipline:**
   - Write `deliverable/PREREGISTRATION.json` and `deliverable/PREREGISTRATION.sha256` BEFORE running sweeps, specifying the 16 paired seeds, exact primary two-sided sign-test family with Holm-Bonferroni correction at $\alpha = 0.05$, exact matched budgets, and explicit falsification/kill gates.
   - Save raw per-seed CSVs (`pairs.csv`, `primary.csv`, plus pillar CSVs), `study.py`, `replay.py`, `verify_exact_oracle.py`, `check_modes.py`, `mode_checks.json`, and `oracle_replay.txt`.
   - ZERO bare `assert` statements (`ast.Assert` count = `0` across every `.py` file!).
   - Verify all 3 strict Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) exit `0`, produce `0` bytes stderr, and reproduce every CSV byte-identically across modes!
4. **Formal Verification (`Init`-only Lean 4.37.1, ZERO Mathlib):**
   - Put Lean project in `deliverable/lean/` with `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.toml` (or `lakefile.lean`), `lake-manifest.json`, core `HybridAlgebra/*.lean` modules (reused cleanly from Stage 1 where needed — keep build fast and modular!), new `Transfer.lean` proving the Stage-2 ML transfer & stress-arm theorems (e.g., exact fiber drift under $\epsilon > 0$ noisy parser, exact LP vs disjoint gap on $K_4$/$K_5$ relational graphs, exact zero-error collision under $M < 2^k$ vs bounded-error hash collision probability bound!), `Check.lean`, and `check.sh`.
   - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, or warnings.
   - `check.sh` MUST run `lake build --wfail`, `leanchecker --fresh` (NEVER `--help`!), and `#print axioms` on EVERY declared theorem confirming only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Save full output to `deliverable/lean_replay.txt`.
   - Remove `deliverable/lean/.lake/` BEFORE sealing `SHA256SUMS`!
5. **External Prose & Hygiene (`apros` Gate — Mandatory):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before writing `deliverable/FINDINGS.md` (`<= 30` lines), `deliverable/README.md`, and `deliverable/HYBRID_GRAPH_TRANSFER_REPORT.md`.
   - Every single numerical figure in `FINDINGS.md` and `HYBRID_GRAPH_TRANSFER_REPORT.md` MUST match the exact fractions/percentages in the raw CSVs and oracle output (zero imprecise shorthand or mismatched denominators!).
   - Zero internal tracking IDs (`V1`..`V20` word-boundary, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero `/home/` paths, zero usernames, zero em-dashes (U+2014 `—`), zero model/vendor/CLI names, zero `.html` files, honest `N0`/`N1` attribution (zero `N2` claims).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on all 3 Markdown files and fix until `0 failures, 0 warnings`.
6. **Seal `SHA256SUMS`:**
   - Remove all `.lake/`, `__pycache__/`, and `.pyc` files from `deliverable/`.
   - Generate `deliverable/SHA256SUMS` (sorted relative paths, excluding `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` passes 100% OK.
   - Confirm Stage-1 source deliverable checksums remain untouched.
