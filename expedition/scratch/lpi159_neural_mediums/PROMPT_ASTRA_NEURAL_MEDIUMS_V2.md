# LPI-159 Frontier Mathematical-to-Neural Medium Blueprint (Write-First Fast Pass)

## Execution Discipline (CRITICAL)
- **DO NOT run any Lean builds, Python verification scripts, or repo-wide greps.** Upstream Lean hashes and exact-Q verifiers are ALREADY verified (`SchurGreenMaster.lean` 30 thm, `TapTripod.lean` 22 thm, `SabraPrime.lean` 13 thm, `UniversalCurvatureRigidity.lean` 177 thm).
- Read ONLY these compact context files (max 2 read steps), then **IMMEDIATELY write** both output files:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/PREREG_LPI159_NEURAL_MEDIUMS.md`
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/physics_continuum_bridge/lpi158_why_peel/SUMMARY_CONTINUUM_MASTER_PR.md`
  3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/physics_continuum_bridge/SUMMARY_CONTINUUM_PR.md`
  4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/SUMMARY_VIBE_STAGE1.md` (if it exists; skip if absent).

## Deliverables (MUST WRITE BOTH FILES)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/REPORT_ASTRA_NEURAL_MEDIUMS.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/SUMMARY_ASTRA_NEURAL_MEDIUMS.md` (strictly <= 30 lines, dense equations, novelty tags `N0`/`N1`, top 3 Stage-2 experiments).

## Required Rigorous Technical Content (Zero Vocabulary Smuggling)
1. **First-Principles "Medium" Diagnosis (`SOP-27` Why-Peel + Puzzle Artwork):**
   - Pinpoint why flat Euclidean `R^d` + float32 + BPE + softmax dot-product attention is structurally mismatched to (a) correlated/partial data, (b) exact arithmetic/integers, and (c) asymmetric logic/contradiction — anchored directly on our exact proved obstructions:
     * Tripod squared-distance obstruction (`TapTripod.lean`: `C_o = 2I_3 - 11^T`, `det = -4`, inertia `(2,1,0)`, Cayley-Menger `8` vs `-32`, squared ratio `9/4`)
     * Bordered Schur-Green & Second Pivot (`SchurGreenMaster.lean`: `H - Q_T = (H - Q_U) + ||(Pi_U - Pi_T)Y||^2`, `C_T^perp = G_T - v_T v_T^T / H`, `K_4` global compatibility wall `H/log p = 15 vs 12`)
     * Bures-Wasserstein breaking CAT(0) (`sqrt(82) > 9` vs affine-invariant `SPD(n)`)
     * Valuation-only carry kill (`p=3`: `1+1=2` vs `1+2=3`)
     * Symmetric PSD blindness to directed order/contradiction vs Regime-III Krein / commutator curvature `(Q_12^2 + Q_21^2)(u-v)^2`
     * Strassen primal-dual witness (`rel_of_forall_lt`) + noncrossing monotonicity.

2. **Three Exact, Non-Smuggled Computational Mediums** (exact forward/backward equations, O(·) complexity, tensor-core GEMM hardware feasibility, and honest Law-4 prior-art diff `N0`/`N1`):
   - **Medium I (Data — Grounded Schur-Green + Second-Pivot Conditioning Medium):**
     * Exact rank-d Woodbury / Faddeev-LeVerrier `O(N d^2)` & `O(d^2)` incremental KV-state, exact Bessel slack `s_T = H - Q_T >= 0` epistemic residual & contradiction trigger, second pivot `C_T^perp` pairwise rigidity, Theorem E balanced-gap active context selection (`sum (x^3 - x)/(3n^2)`).
     * Brutal prior-art diff vs Softmax Attention, Linear Attention, DeltaNet, MesaNet, TTT, Kalman/GP memory (explicitly tag what is `N0` vs `N1`).
   - **Medium II (Numbers — Adelic Haar-Ultrametric Residue-Tower Medium):**
     * Exact CRT + prime-power digit-filtration tree encoding (`HasFullNorm.inner_digitPoint_info`, Theorem C Haar-weighted grounded-Green tree Gram `G_tower` with sparse parent-child inverse `S_tower`) + archimedean `log|n|` + carry-aware residue ring ops (explicitly respecting the valuation-only kill!).
     * Brutal prior-art diff vs Abacus, xVal, RNS/CRT NNs, Fourier features, p-adic NNs, hyperbolic trees.
   - **Medium III (Logic — CAT(0) Primal-Dual Strassen + Regime-III Krein Entailment Medium):**
     * Affine-invariant/log-Euclidean `SPD(n)` (avoiding Bures `sqrt(82)>9`) for unique convex constraint projection + Primal-Dual Strassen witness layer (`(primal, dual)` with exact zero gap iff consistent + noncrossing monotonicity) + Regime-III Krein symmetric/skew split for asymmetric entailment `A -> B` and cycle contradiction.
     * Brutal prior-art diff vs Order Embeddings, Box Embeddings, Lorentz/Hyperbolic Entailment Cones, SATNet/DiffLog.

3. **Unified Tensor-Core-Friendly Product Medium & Bridge to Existing ML Stack:**
   - How Mediums I, II, III compose cleanly as specialized heads/adapters on a standard Transformer backbone (avoiding GPU tensor-core bottlenecks and destructive interference).
   - Exact operator bridges to `SiliQuant` (`H_a = H + aI` = grounded Schur metric), `SiliSense` (Faddeev-LeVerrier `O(Nd^2)` pushforward), and `Model Specializer` + `inkling-2-mini-base` vs post-trained diff diagnostics (3 exact measurements to test on real LLM weights/activations).

4. **Brutal Kill List (>= 5 dead ends):**
   - Explicitly kill seductive but broken ideas (e.g., dense `O(N^3)` Schur without rank-d dual, valuation-only addition, Bures as CAT(0), naive curved-manifold matmul replacing tensor-core GEMMs, claiming vocabulary-level unity).

5. **Concrete Stage-2 Execution Roadmap (`inkling-2-mini-base` + `Moissanite-Labs` repo target):**
   - Parameter-matched, falsifiable Stage-2 experiments with hard pass/kill gates.
