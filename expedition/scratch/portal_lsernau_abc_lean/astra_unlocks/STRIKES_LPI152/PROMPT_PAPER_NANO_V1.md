# PAPER COMPILATION V1 (Mistral 5 Nano): Comprehensive Research Paper on Our Layer-Peeling Analysis & Extensions of `lsernau/abc-lean`

## Mandatory Style & Hygiene Rules (`SOP-24` `apros` + Law 4)
1. First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (strictly concise read) to follow Raz's external academic voice: conceptually dense, clear logical flow, exact uncertainty accounting, British/clean academic spelling where natural, ZERO AI hype or stock transitions ("In this groundbreaking paper...", "delve into", "tapestry").
2. **ZERO INTERNAL IDs OR HOST PATHS:** NEVER include `LPI-*`, `SOP-*`, `S1..S6`, `S6B`, `AUDIT-*`, `EXP-Q*`, `KG-*`, `CS-*`, or `[REDACTED_SECRET:unix_home_path]` anywhere in the manuscript! Use clean mathematical section names, standard citations, and relative repo/file references (`repo/src/...`).
3. **STRICT LAW-4 PROVENANCE HYGIENE:** Every theorem, bound, or obstruction MUST be explicitly tagged in a structured Provenance & Verification Ledger as one of:
   - `[Verified Lean 4]` (compiled with standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`),
   - `[Conditional Lean 4]` (compiled clean in Lean 4 under an explicit stated hypothesis, e.g., `at70` conditional on `Few p` for `p > 1800`),
   - `[Analytic Derivation]` (rigorous mathematical proof on paper, not yet formalized in Lean 4),
   - `[Verified Obstruction]` (formalized or exact structural impossibility / counterexample).

## Source Corpus to Synthesize (Read the Summaries + Key Sections of Treatises)
Under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/`:
- `SUMMARY_S1.md`, `SUMMARY_S2.md`, `SUMMARY_S3.md`, `SUMMARY_S4.md`, `SUMMARY_S5.md`, `SUMMARY_S6.md`, `SUMMARY_S6B.md`, `SUMMARY_LPI151.md`, `SUMMARY_LPI151_ASTRA.md`
- Key sections (read targeted slices as needed) of `LPI151_SPINE_EXPLANATION_AND_WHYPEEL.md`, `LPI151_ASTRA_SEAM_DEEPDIVE.md`, `S3_DERIVED_SYZYGY_ASTRA.md`, `S6_FIVE_PATH_CONVERGENCE_BRAID.md`, `S6B_ADVERSARIAL_CONVERGENCE_MISTRAL5.md`
- Also check existing compiled Lean unlock filenames in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/` (`FermatSharp.lean`, `BealOfABC.lean`, `Erdos936FromAbc.lean`, `Erdos977FromAbc.lean`, `SeedCatalytic.lean`, etc.).

## Deliverables (Write ALL THREE under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/paper_abc_peel/`)
1. `PAPER_OUTLINE_AND_CLAIM_MATRIX.md` — Master section architecture + exhaustive Claim-Status Table (every theorem, equation, Lean file:line citation, axiom list, and provenance tag) + exact slots reserved for the 5 parallel strikes currently compiling (Erdős `#977`/Eq. `(G)`, `at70` unconditional attempt, `sparse_overlap`/`four_uniform`/`factorial_three_high`, Brownian-Gram Dirichlet-energy Lean proof & Gaussian GHZ/SSA peel, and the Meta-Primitives / Puzzle-Artwork synthesis).
2. `PAPER_DRAFT_V1.md` — Full, publication-grade Markdown draft (~3,500–5,500 words) covering:
   - Abstract & Introduction (the 287-theorem Lean 4 edifice, why structural layer-peeling exposes its minimal spine and latent consequences)
   - Section 2: Audit of the 287-Theorem Dependency DAG & Semantic Trust Taxonomy (`69` pure-Mathlib strong, `140` custom-def faithful, `78` restricted/weak; axiom verification)
   - Section 3: The Four-Arrow Core Spine — From Cantor Diagonalization (`+1/4 mod 1` + Pratt Shellsort) and Strassen Duality (`rel_of_forall_lt`) through Partial-Transpose Quadratic Convexity (`δ² ≤ 32² L(L-d)`, `ν(t,1)=1+t²+o(t²)` — proving `|t|^p` impossible) and Self-Rate Subtraction (`(s-t)²/2`) to `AdelicModel`, `CAT(0)` Geometry, and Calculus-Free Digit Entropy (`‖𝓘(Z)‖² = H(Z)`)
   - Section 4: The Full-Norm Interface & Prime-Power Brownian-Gram / Dirichlet-Energy Theorem (`HasFullNorm.inner_digitPoint_info`, Equation `(A)` `⟨ζ_{b_s}, ζ_{b_z}⟩ = (log q) E(min(s,z))`, `det G = ∏ δ_i > 0`, `vᵀG⁻¹v = ∑(v_i - v_{i-1})²/δ_i`, and why continuous Haar does NOT replace discrete Boltzmann Gibbs)
   - Section 5: Effective `abc` Tightening (`89 → 84 → 74 → 72 → conditional 70`) & The Gibbs-Legendre Optimality Wall (`sup_z(qz-E(z)) = min E[Uf]`, `log₂ m = D/512 + O(1)`)
   - Section 6: Arithmetic Unlocks — Belyi-Syzygy Orbifold Defect Master Criterion (`Q_syz > 1 ⇔ s > 2 + R_out`), Destroying the Exponent-2 Obstruction on Erdős `#977` via Order-Class Sorting & Full-Mass Non-Wieferich Sum Eq. `(G)`, `sparse_overlap`, `four_uniform`, `factorial_three_high`
   - Section 7: Cross-Domain Verdicts & Exact Obstructions (`catalytic_square_obstruction` vs CVZ noncrossing monotonicity, `map_add_eq_mul'` vs holographic SSA + open Gaussian GHZ-submodularity seam, Ihara/Ramanujan, higher-order beyond-$t^2$ limits)
   - Section 8: Discussion & Open Horizon (placeholder slot for the Meta-Primitives / Puzzle-Artwork reflection & incoming Lean compilation receipts)
3. `paper.tex` — Clean, compiling-ready LaTeX master manuscript (`article` / `amsart` style with proper line-wrapping, `\usepackage{microtype}`, no title overflow!) mirroring `PAPER_DRAFT_V1.md` with exact math environments (`theorem`, `proposition`, `remark`, `conjecture`).
4. `SUMMARY_PAPER_V1.md` (STRICTLY <= 30 lines: word count, exact claim counts by provenance tag, open slots awaiting Strikes 1–5, and LaTeX cleanliness status).
