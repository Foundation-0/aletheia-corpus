# SUMMARY: SOP-25 x SOP-27 Audit · LPI-161

**P4 Lean audit** (`SelbergZerosFull.lean`, 338,965 bytes, 7,879 lines, Zenodo doi:10.5281/zenodo.25378276):
- `sorry`=0, `admit`=0, `axiom`=0, `native_decide`=0, `unsafe`=0, `implemented_by`=0, `external`=0, `opaque`=0
- `partial`=3 (all in comments, not keyword)
- Axioms: propext, Classical.choice, Quot.sound only (standard Lean)
- `IsSelberg F` = S1(Dirichlet+a₁=1) ∧ S2(continuation+FiniteGrowth) ∧ S3(GammaData.Equation) ∧ S4(Ramanujan) ∧ S5(EulerLog, θ<1/2)
- **S1–S5 verdict: ALL 5 PRESENT.** One caveat: S3 functional equation only at "ordinary points" (excludes gamma poles, s=0,1), not full meromorphic identity.
- Main theorem: `not_selbergGRH : ¬ SelbergGRH` via proof-by-contradiction chain: SelbergGRH → ZeroFree → ShortIntervalPrimes → Theorem11 → RealCounterexample → contradiction.
- `degree25_counterexample`: ∃ F, z with Member F 25 ∧ Local25 F ∧ 1/2<Re(z)<1 ∧ Im(z)>0 ∧ F(z)=0 ∧ F(z̄)=0.

**P_t(X) = 1−tX+tX²⁴−X²⁵ unit-circle roots:**
- Lean proves: |t| ≤ 1 → all 25 roots satisfy ‖X‖=1 (theorem `root_on_circle`, via `modulus_identity` + `no_inner_root` + `P_reciprocal`)
- Python numerical scan: all roots on |X|=1 for **t ∈ [−1, ≈1.086]** (extends slightly beyond paper's claimed [−1,1])
- Factorization confirmed: P_t(X) = (1−X²⁵) − tX(1−X²³)

**Top 4 P1 (NousResearch) overlaps (Law 5, domain-stripped):**
1. **Instanton symbols** (H^k(K,ξ), exterior quotients, Koszul) → `Foundation-0/continuum` (ASD/Yang-Mills, Schur-complement/Krein sheaf cohomology)
2. **Attention barrier** (spread-bounded gap-embedding for disjointness) → `LPI-159` neural mediums (SchurGreen/BorderedBessel/KreinStrassen spectral gaps)
3. **Clifford+T** (GF(2^k) T-count, VarTodd) → `Moissanite-Labs/siliquant` (discrete_sign_pruning_mask, codebook pruning)
4. **Spectral Turán/Wegner + PPT dichotomy** → `Foundation-0/math0` (spectral extremal combinatorics, matrix analysis clusters)

**P1 hygiene defects (self-reported):** 60 PRs + 74 issues all by @docxology, 0 comments; SHA-256 mismatches; cached-as-fresh results; Python optimization bypassing checks; AI-generated proofs submitted to self-operated Palomar registry.

**Selberg-vs-HasFullNorm rigidity peel (1 line):**
P4 — if non-vacuous — certifies that analytic FE + Ramanujan + continuous-parameter Euler product are NOT sufficient for GRH; the missing axiom is arithmetic discreteness of local factors (integral Hecke eigenvalues / GL_n automorphy / Haar-digit rigidity), pinpointing the exact gap in math0's `HasFullNorm` law.
