# Task: Fold `Astra.dirichlet_bessel` and `Astra.tripod_gram_not_psd` into `UniversalCurvatureRigidity.lean`

You are extending your own compiled Lean 4.36.0 file:
- Target file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/UniversalCurvatureRigidity.lean`
- Lean checkout root: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`
- Context (optional reference):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/UNIVERSAL_CURVATURE_RIGIDITY_ASTRA.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/SUMMARY_LPI154.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/BrownianGramDirichlet.lean`

## Exact Deliverables (ALL 0 `sorry`, 0 warnings, `#print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]`)

1. **Nested-Filtration Dirichlet–Bessel Theorem (`Astra.dirichlet_bessel` + equality criterion `Astra.dirichlet_bessel_eq_iff` if clean):**
   - Given a full-norm envelope `X.HasFullNorm a V`, a uniform `Z` with `V.FactorsThrough Z`, and a monotone chain (or pairwise-disjoint/incremental family of profiles) $0 = b_0 \le b_1 \le \dots \le b_m \le a$ (or explicit incremental nonnegative profiles $d_i \ge 0$ with $\sum_i d_i \le a$ and pairwise disjoint / orthogonal Haar pairings `profileInner (d i) (d j) = 0` for `i ≠ j` — check which formulation holds EXACTLY without false orthogonality assumptions! Notice: for nested indicators / nested digit cuts on a Haar-weighted domain, `profileInner (b_i - b_{i-1}) (b_j - b_{j-1})` is ONLY diagonal if the increments have disjoint supports — e.g., when $b_i = b_{i-1} + d_i$ with `profileInner (d i) (d j) = 0` for `i ≠ j`, OR when we formulate the general Brownian-Gram filtration where $G_{ij} = \min(t_i, t_j)$ from `BrownianGramDirichlet.lean` via `I(b_i, b_j) = I(b_{min(i,j)}, b_{min(i,j)})`! **WAIT — CHECK THAT!** If `b_i` is an increasing chain of `{0,1}`-valued / indicator digit profiles (or any profiles satisfying `I(b_i, b_j) = I(b_{\min(i,j)}, b_{\min(i,j)})`), THEN the Gram matrix $G_{ij} = I(b_i, b_j)$ is LITERALLY the Brownian-motion Gram matrix $\min(t_i, t_j)$ with $t_i = I(b_i, b_i)$ and increments $\delta_i = t_i - t_{i-1} = I(b_i - b_{i-1}, b_i - b_{i-1})$! And applying your ALREADY-PROVED `Astra.information_bessel` + `BrownianGram.inv_gram` / `dirichlet_energy` gives IMMEDIATELY:
     $$\sum_{i=1}^m \frac{\big(M(b_i) - M(b_{i-1})\big)^2}{\delta_i} \;\le\; H(Z)$$
     with equality iff the exact cone identity holds!).
   - Verify whether for general nested profiles $0 \le b_0 \le \dots \le b_m$ (non-indicator), $I(b_i, b_j) = I(b_{\min(i,j)}, b_{\min(i,j)})$ fails (it DOES for non-indicator functions like $b_1 = 1, b_2 = 2$ since $I(1,2)=2 \ne 1 = I(1,1)$!), whereas for **orthogonal-increment profiles** ($b_i = \sum_{k \le i} d_k$ with `profileInner (d j) (d k) = 0` for $j \ne k$, which includes EVERY increasing family of indicator digit profiles / threshold cuts!), $I(b_i, b_j) = \sum_{k \le \min(i,j)} \delta_k = \min(t_i, t_j)$ is **100% EXACT**!
   - Prove BOTH:
     * (a) `Astra.filtration_gram_eq_brownian`: for orthogonal-increment profiles $b_i = \sum_{k \le i} d_k$ with $\delta_k = I(d_k, d_k)$, the Haar Gram matrix equals the Brownian Gram matrix $I(b_i, b_j) = \min(t_i, t_j)$ (connecting directly to `BrownianGram`!),
     * (b) `Astra.dirichlet_bessel`: under `X.HasFullNorm a V`, `Uniform Z`, `V.FactorsThrough Z`, orthogonal increments $\sum_k d_k \le a$ with $\delta_k > 0$,
       $$\sum_{k} \frac{M(d_k)^2}{\delta_k} \;=\; \sum_{k} \frac{\big(M(b_k) - M(b_{k-1})\big)^2}{\delta_k} \;\le\; H(Z)$$
       (plus a clean indicator-filtration specialization if `DigitProfile` has indicator/characteristic profiles in `New/ModP/DigitProfile/`, so a concrete arithmetic filtration satisfies the hypothesis automatically!).

2. **Explicit Curved-Cone Obstruction Witness (`Astra.tripod_gram_not_psd`):**
   - Formalize the exact boundary witness noted at the bottom of `UNIVERSAL_CURVATURE_RIGIDITY_ASTRA.md`: using the tripod cone already defined in `Lib/CatZero/Basic.lean:73-79` (check its exact declaration name!), prove that its $3 \times 3$ inner-product Gram matrix fails positive semidefiniteness (specifically the all-ones vector gives quadratic form $-3 < 0$), proving in Lean that arbitrary `CatZeroCone` Gram matrices need NOT be PSD and `HasFullNorm` is genuinely load-bearing!

3. **Compile & Verify (`K-06` lock):**
   - Run:
     ```bash
     cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo && \
       flock /tmp/aletheia_lean_abc.lock lake env lean \
       [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/UniversalCurvatureRigidity.lean
     ```
   - Ensure **exit code 0, 0 `sorry`, 0 warnings**, and `#print axioms` on EVERY new theorem prints ONLY `propext`, `Classical.choice`, `Quot.sound` (or subset).

4. **Update Docs (`<=25L` summary + brief addendum):**
   - Append a concise 10-line addendum to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/UNIVERSAL_CURVATURE_RIGIDITY_ASTRA.md` documenting `Astra.filtration_gram_eq_brownian`, `Astra.dirichlet_bessel`, and `Astra.tripod_gram_not_psd`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/SUMMARY_LPI153_ASTRA.md` (`<=25 lines` strict!): list total theorem count, exact file path, SHA-256 of `UniversalCurvatureRigidity.lean`, exact `#print axioms` verdict, and the 3 key headline equations.
