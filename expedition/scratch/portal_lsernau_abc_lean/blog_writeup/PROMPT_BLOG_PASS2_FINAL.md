# Task: Final Polish & Fact-Lock Pass (`BLOG_CURVATURE_RIGIDITY_FINAL.md`)

Read:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/blog_writeup/BLOG_CURVATURE_RIGIDITY_V1.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/SUMMARY_LPI153_ASTRA.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/UNIVERSAL_CURVATURE_RIGIDITY_ASTRA.md` (lines 85–end for the new Dirichlet–Bessel & tripod addendum)

## Exact Changes Required
1. **Upgrade all previously "pending" Dirichlet–Bessel & tripod items to VERIFIED Lean 4:**
   - `UniversalCurvatureRigidity.lean` now contains **50 compiled theorems** (`53/53` `#print axioms` checks = `[propext, Classical.choice, Quot.sound]`, Lean 4.36.0 exit 0, 0 `sorry`, 0 warnings).
   - Confirm exact public declaration names (using clean public namespace `CurvatureRigidity.*` — NEVER `Astra.`!):
     * `CurvatureRigidity.universal_curvature_rigidity`, `CurvatureRigidity.haar_entropy_energy`, `CurvatureRigidity.information_bessel`, `CurvatureRigidity.augmented_gram_psd`, `CurvatureRigidity.height_variation`, `CurvatureRigidity.height_rigidity`, `CurvatureRigidity.height_cut_rigidity`, `CurvatureRigidity.zeta_witt_bridge`, `CurvatureRigidity.gibbs_brownian_gram`
     * `CurvatureRigidity.filtration_gram_eq_brownian` ($G_{ij} = I(b_i, b_j) = \min(t_i, t_j)$)
     * `CurvatureRigidity.dirichlet_bessel` ($\sum_k M(d_k)^2/\delta_k = \sum_k (M(b_k)-M(b_{k-1}))^2/\delta_k \le H(Z)$) & `CurvatureRigidity.dirichlet_bessel_eq_iff` (equality iff the lift of $\sum_k (M(d_k)/\delta_k) d_k$ equals $\mathcal{I}(Z)$), plus the direct inverse-Gram proof on nested indicators including low digits of uniform prime-power residues!
     * `CurvatureRigidity.tripod_gram_not_psd`: full constructed `CatZeroCone` instance for the tripod (upstream only mentioned it in a comment) + Lean proof that $\mathbf{1}^\top G_{\mathrm{tripod}} \mathbf{1} = -3 < 0$.
   - Keep honest scope note: the raw-cone (general curved cone without `HasFullNorm`) Dirichlet–Bessel bound fails by the exact tripod obstruction; only the `HasFullNorm` orthogonal-increment filtration version holds universally.
2. **Tighten & Polish (`apros` voice):**
   - Sharpen any slightly slack paragraphs, keep British spelling consistent, ensure smooth flow and punchy pacing (~2,600–3,200 words), zero generic AI phrasing, zero repetition.
   - Verify EVERY math expression is KaTeX 0.16.11 clean (`$...$`, `$$...$$`, balanced delimiters, no exotic macros).
   - Remove any mention of contributing upstream to `lsernau/abc-lean` (we publish our companion formalisations in `Foundation-0/math0`, pinned against `lsernau/abc-lean` commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, and link clean repository paths `studies/abc-curvature-rigidity/lean/...`).
3. **Hard Zero-Leak Grep Gate:**
   - Run a grep check on `BLOG_CURVATURE_RIGIDITY_FINAL.md` confirming **0 matches** for: `LPI-|SOP-|EXP-|AUDIT-|CS-|KG-|Strike |Astra|Mistral|Claude|Aletheia|/home/|scratch/|expedition/|task-`.

## Outputs
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/blog_writeup/BLOG_CURVATURE_RIGIDITY_FINAL.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/blog_writeup/SUMMARY_BLOG_FINAL.md` (`<=20 lines`: word count, grep-gate count = 0, exact Lean declaration list confirmed, ready for HTML subpage build).
