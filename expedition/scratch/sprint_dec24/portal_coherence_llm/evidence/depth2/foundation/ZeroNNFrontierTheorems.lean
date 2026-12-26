/-
Rung 0 (substrate) — ZERO-NN FRONTIER THEOREMS: SECOND-ORDER SPHERICAL MOMENT
EXPANSION & NEMATIC UNIFORMITY, FROZEN-BATH ONLINE SPHERE RETRACTION & MATRIX
LIPSCHITZ STABILITY, DISCRETE GAUGE-SYMMETRY OBSTRUCTION FOR METRIC ALIGNMENT,
AND CROSS-MODAL ORTHOGONAL COMPOSITION & GRASSMANN PROJECTOR TRANSFER BOUNDS.

This module formalizes four self-contained finite-dimensional algebraic, geometric,
calculus, and group-theoretic theorem families on `ℝ^D`, `S^{D-1}`, finite similarity
kernels, and `O(D) = Matrix.orthogonalGroup (Fin D) ℝ`:

WHAT IS PROVEN (kernel-checked; Mathlib + Foundation.Meta only, zero `sorry`):
1. **Theorem Family 1 — Second-Order Spherical Moment Expansion & Nematic Uniformity:**
   - `infonce_second_order_eq_mean_plus_nematic`:
     For any `0 < N`, `D : ℕ`, `z : Fin N → Fin D → ℝ`, and `β : ℝ`, the exact double-averaged
     quadratic Taylor polynomial of the pairwise kernel `exp(β ⟨z_i, z_j⟩)` (first and
     uncentered second moment; NOT the second cumulant or log-sum-exp, which agree only when
     `meanVec z = 0`) satisfies:
       `(1 / N²) ∑_i ∑_j (1 + β ⟨z_i, z_j⟩ + (β² / 2) ⟨z_i, z_j⟩²)
         = 1 + β ‖meanVec z‖² + (β² / 2) ‖nematicCov z‖_F²`,
     where `nematicCov z := (1 / N) ∑_i z_i z_iᵀ` is the uncentered empirical second-moment
     (nematic orientation) tensor.
   - `frobSq_traceless_pythagorean`:
     For ALL `D : ℕ` (including `D = 0`) and any `M : Matrix (Fin D) (Fin D) ℝ`, exact
     orthogonal decomposition into isotropic trace part and traceless nematic Q-tensor part:
       `‖M‖_F² = (tr M)² / D + ‖M - (tr M / D) I‖_F²`.
   - `nematic_cov_frobSq_lower_bound`:
     For all `N, D : ℕ`, proves BOTH the trace identity
       `∑_k (nematicCov z)_{kk} = (∑_i ‖z_i‖²) / N`
     and the Cauchy–Schwarz trace bound
       `(∑_k (nematicCov z)_{kk})² ≤ D · ‖nematicCov z‖_F²`.
   - `unit_sphere_nematic_isotropy_bound`:
     For `0 < N` and unit-sphere states (`∀ i, ‖z_i‖² = 1`, which automatically forces `0 < D`),
       `0 < D`, `tr(nematicCov z) = 1`,
       `‖nematicCov z‖_F² = 1 / D + ‖nematicCov z - (1 / D) I‖_F²`,
       `1 / D ≤ ‖nematicCov z‖_F²`, with equality IF AND ONLY IF `nematicCov z = (1 / D) I`.
   - `isotropic_nematicCov_requires_card_ge_dim`:
     Rank lower bound: if `nematicCov z = (1 / D) I`, then `D ≤ N`.
   - `antipodal_basis_isotropic_equilibrium_witness`:
     Concrete non-vacuity witness for every `0 < D` on `N = 2 D` unit vectors (`±e_k`):
     `∀ i, ‖z_i‖² = 1`, `meanVec z = 0`, `nematicCov z = (1 / D) I`, attaining the global
     unit-sphere minimum `1 + (β² / 2) (1 / D)` of the second-order pairwise polynomial for
     every `β ≥ 0` (proven against all unit ensembles `w : Fin N → Fin D → ℝ` with `0 < N`).
   - `nematic_mean_uniformity_directional_deriv`:
     Exact `HasDerivAt` single-site directional derivative of
       `Φ(z) = (γ_m / 2) ‖meanVec z‖² + (γ_nem / 4) ‖nematicCov z‖_F²`
     for arbitrary `γ_m, γ_nem : ℝ` under `ε ↦ Function.update z i₀ (z i₀ + ε • δ)` at `ε = 0`,
     equaling `(1 / N) ⟨γ_m · meanVec z + γ_nem · (nematicCov z) z_{i₀}, δ⟩`
     (matching `∇_{z_{i₀}} Φ`; `-∇Φ` is uniformity-promoting / repulsive when `γ_m, γ_nem ≥ 0`).

2. **Theorem Family 2 — Frozen-Bath Online Insertion, Retraction & Matrix Lipschitz Stability:**
   - `tangProj_orthogonal`:
     For `normSq z = 1`, `⟨tangProj z g, z⟩ = 0`.
   - `tangProj_ascent_nonneg`:
     For `normSq z = 1`, `⟨g, tangProj z g⟩ = ‖tangProj z g‖² ≥ 0`, vanishing iff
     `tangProj z g = 0`, iff `∃ λ : ℝ, g = λ • z`, with uniqueness `∀ λ, g = λ • z → λ = ⟨g, z⟩`
     (exact first-order Lagrange stationarity on `S^{D-1}`).
   - `retraction_normSq_ge_one` & `retraction_on_sphere`:
     For `normSq z = 1` and ANY `g : Fin D → ℝ`, `η : ℝ`,
       `‖z + η · tangProj z g‖² = 1 + η² ‖tangProj z g‖² ≥ 1 > 0`,
     so `sphereRetract z g η = (z + η · tangProj z g) / √(‖...‖²)` is unconditionally
     non-singular (never divides by zero) and satisfies `normSq (sphereRetract z g η) = 1`.
   - `retraction_first_order_ascent`:
     For `normSq z = 1`, proves the exact all-`η` derivative
       `HasDerivAt (fun t => ⟨g, sphereRetract z g t⟩) (s (1 - a η) / (√(1 + η² s))³) η`
     (specializing at `η = 0` to `s = ‖tangProj z g‖²`, with `0 < s ↔ tangProj z g ≠ 0`, and
     explicitly proving that when `tangProj z g ≠ 0` and `a = ⟨g, z⟩ > 0`, the derivative is
     strictly negative for every `η > 1 / a`, so the retraction curve is not monotone on `[0, ∞)`),
     AND proves the exact finite-step strict-ascent characterization for `tangProj z g ≠ 0`,
     `0 < η`: unconditional when `a ≤ 0`; exact iff `η (a² - s) < 2 a` when `a > 0`; sufficient
     condition `η a ≤ 2` for all `a ∈ ℝ`.
   - `frozen_bath_zero_anchor_drift` & `frozen_bath_retracted_query_persistence`:
     Under any `T`-step iteration `(frozenBathStep update_q)^[T] (anc, q)` of the decoupled
     frozen-bath transition `(anc, q) ↦ (anc, update_q anc q)`, all anchor coordinates,
     `meanVec anc`, and `nematicCov anc` are identically invariant; when `update_q` applies
     `sphereRetract`, a unit query remains on `S^{D-1}` for every `T : ℕ`.
   - `nystrom_operator_lipschitz` & `nystrom_lipschitz_rank1_sharp`:
     For any `P : Matrix (Fin M) (Fin D) ℝ` and `k₁, k₂ : Fin M → ℝ`,
       `‖Pᵀ k₁ - Pᵀ k₂‖² ≤ ‖P‖_F² · ‖k₁ - k₂‖²`
     (and square-root Lipschitz bound `√‖Pᵀ k₁ - Pᵀ k₂‖² ≤ √‖P‖_F² · √‖k₁ - k₂‖²`),
     with exact equality witnessed for every rank-1 matrix `P i j = u i · v j` along `k₁ - k₂ = u`.

3. **Theorem Family 3 — Discrete Gauge-Symmetry Obstruction for Unsupervised Metric Alignment:**
   - `gramAut_subgroup`:
     For any `G : α → α → ℝ`, `gramAut G : Subgroup (Equiv.Perm α)` is closed under `1`, `*`,
     `⁻¹`, and on finite `[Fintype α]` coincides exactly with the zero set of the discrete
     permutation Gromov–Wasserstein quadratic distortion
       `gwQuadraticLoss G σ = ∑_i ∑_j (G (σ i) (σ j) - G i j)² = 0 ↔ σ ∈ gramAut G`.
   - `block_domain_swap_obstruction` & `domain_symmetric_gram_witness`:
     For `α = Fin K × Fin m` (`0 < m`) and ANY domain-symmetric kernel `G`
     (`G (c₁, r₁) (c₂, r₂) = if c₁ = c₂ then G_in r₁ r₂ else G_out r₁ r₂`), every domain
     permutation `π : Equiv.Perm (Fin K)` lifts via `domainLift π = Prod.map π id` into
     `gramAut G` (zero GW loss); `domainLift` is an injective group homomorphism, forcing
       `K! ≤ |gramAut G|` (strictly `> 1` for `K ≥ 2`, and `≥ 120` for `K = 5`).
     Explicitly witnessed for all `K, m` by a real Euclidean Gram matrix
     `G (c₁, r₁) (c₂, r₂) = ⟨x(c₁, r₁), x(c₂, r₂)⟩` in `ℝ^K` with disjoint within/cross-domain
     values, where the `K!` bound is proved **exact**: `|gramAut G| = K!` whenever `0 < m`.
   - `one_anchor_per_domain_breaks_swap_symmetry`:
     Sharp anchor-count threshold for `domainLift`: fixing one anchor `(c, r_c)` in all `K`
     domains—or even in `K - 1` domains—forces `π = 1`; conversely, leaving any two distinct
     domains `c₁ ≠ c₂` unanchored always permits the nontrivial swap
     `domainLift (Equiv.swap c₁ c₂) ∈ gramAut G` fixing all other domains.
   - `domain_separated_anchors_prevent_cross_domain_leakage`:
     For ARBITRARY `σ ∈ gramAut G` (not assumed a priori to be a `domainLift`), whenever
     within-domain and cross-domain values are disjoint (`∀ r₁ r₂ r₃ r₄, G_out r₁ r₂ ≠ G_in r₃ r₄`)
     and `σ` fixes one anchor `(c, r_c)` in at least `K - 1` domains (in particular all `K`),
     EVERY entity stays inside its own domain: `∀ c s, (σ (c, s)).1 = c`.

4. **Theorem Family 4 — Cross-Modal Orthogonal Alignment Composition & Grassmann Projector Bounds:**
   - `ortho_preserves_frobSq`:
     Exact characterization of `Matrix.orthogonalGroup (Fin D) ℝ` (full `O(D)`, reflections
     included) and invariance `‖X R‖_F² = ‖X‖_F²` and `‖X Rᵀ‖_F² = ‖X‖_F²`.
   - `frob_triangle_bound`:
     General Frobenius triangle inequality for arbitrary matrices `A, B, C : Matrix (Fin m) (Fin n) ℝ`:
       `√‖A - B‖_F² ≤ √‖A - C‖_F² + √‖B - C‖_F²` and `‖A - B‖_F² ≤ 2 ‖A - C‖_F² + 2 ‖B - C‖_F²`.
   - `cross_modal_procrustes_transfer_bound`:
     Given `X_A, X_B, U : Matrix (Fin N) (Fin D) ℝ` and ANY `R_A, R_B ∈ O(D)`, `R_AB := R_A * R_Bᵀ ∈ O(D)`
     satisfies:
       `√‖X_A R_AB - X_B‖_F² ≤ √‖X_A R_A - U‖_F² + √‖X_B R_B - U‖_F²`
     (plus quadratic bound `≤ 2 ‖X_A R_A - U‖_F² + 2 ‖X_B R_B - U‖_F²` and exact recovery
     `X_A R_A = U ∧ X_B R_B = U → X_A R_AB = X_B`).
   - `orthoProjector_grassmann_transfer_bound` & `orthoProjector_nonvacuity_witness`:
     For orthonormal-column frames `Q_A, Q_B, Q_star : Matrix (Fin D) (Fin r) ℝ` (`Qᵀ Q = 1`)
     with orthogonal projectors `P_X := Q_X Q_Xᵀ`: proves `IsOrthoProjector P_X`, `‖P_A‖_F² = r`,
     right-`O(r)` gauge invariance `(Q_A R)(Q_A R)ᵀ = P_A`, exact Grassmann chordal-distance
     identity `‖P_A - P_B‖_F² = 2 (r - ‖Q_Aᵀ Q_B‖_F²)`, exact equality equivalences
       `P_A = P_B ↔ ‖Q_Aᵀ Q_B‖_F² = r ↔ ∃ R ∈ O(r), Q_B = Q_A R`,
     and the subspace-projector triangle transfer bound
       `√‖P_A - P_B‖_F² ≤ √‖P_A - P_star‖_F² + √‖P_B - P_star‖_F²`.
     `orthoProjector_nonvacuity_witness` proves the exact existence iff
       `(∃ Q : Matrix (Fin D) (Fin r) ℝ, Qᵀ * Q = 1) ↔ r ≤ D`
     (so `orthoProjector_grassmann_transfer_bound` is non-vacuous iff `r ≤ D`) plus a concrete
     nontrivial `D = 2, r = 1` pair with `P_A ≠ P_B`, `‖Q_Aᵀ Q_B‖_F² = 0`, and `‖P_A - P_B‖_F² = 2`.

HARD BOUNDARY (do not round up):
- All theorems here are pure deterministic finite-dimensional mathematics (`root := .mathematics`);
  no empirical dataset, trained neural network, or physical substrate convergence is asserted.
- Family 1 proves the EXACT identity for the quadratic moment truncation
  `1 + β ⟨z_i, z_j⟩ + (β² / 2) ⟨z_i, z_j⟩²` of `exp(β ⟨z_i, z_j⟩)`, NOT the full exponential,
  second cumulant (`‖M₂‖_F² - ‖μ‖⁴`), or log-sum-exp InfoNCE expansion (`‖M₂‖_F² - μᵀ M₂ μ`),
  which agree with `‖nematicCov z‖_F²` only when `meanVec z = 0`. The identifier `nematicCov`
  denotes the **uncentered** empirical second-moment tensor `(1 / N) ∑_i z_i z_iᵀ` (agreeing with
  the centered covariance iff `meanVec z = 0`). Isotropic equilibrium `nematicCov z = (1 / D) I`
  requires `D ≤ N` (`isotropic_nematicCov_requires_card_ge_dim`); `N = 2 D` (antipodal basis) is
  a concrete sufficient witness for simultaneous zero mean and isotropic second moment (a regular
  simplex achieves `N = D + 1`). In `nematic_mean_uniformity_directional_deriv`, `γ_m, γ_nem` are
  arbitrary real numbers; `-∇Φ` is uniformity-promoting / repulsive only when `γ_m, γ_nem ≥ 0`,
  and no separate dynamical force operator is defined in this module.
- Family 2's `retraction_first_order_ascent` is NOT monotone on `[0, ∞)` when `tangProj z g ≠ 0`
  and `a = ⟨g, z⟩ > 0` (its derivative `s (1 - a η) / (√(1 + η² s))³` vanishes at `η = 1 / a`
  and is strictly negative for `η > 1 / a`; when `tangProj z g = 0`, the curve is constant
  `f ≡ a` with `f' ≡ 0`). `frozen_bath_zero_anchor_drift` is a structural invariance theorem for the
  decoupled frozen-bath update `(anc, q) ↦ (anc, update_q anc q)`; it does NOT claim zero drift
  under coupled anchor-query updates. `nystrom_operator_lipschitz` is the general matrix-vector
  Frobenius Lipschitz bound (`‖P‖_op ≤ ‖P‖_F`, tight for rank-1 `P` along `k₁ - k₂ = u`),
  applicable to closed-form Nyström extension operators `k ↦ Pᵀ k`.
- Family 3's `gwQuadraticLoss` evaluates hard permutation plans `σ ∈ Equiv.Perm α` (the discrete
  Monge/QAP specialization of Gromov–Wasserstein over uniform weights, scaled by `|α|²`), NOT
  relaxed continuous doubly-stochastic Birkhoff couplings.
- Family 4's `Matrix.orthogonalGroup (Fin D) ℝ` is the full orthogonal group `O(D)` (including
  improper reflections `det = -1`), NOT restricted to proper rotations `SO(D)`.
  `cross_modal_procrustes_transfer_bound` holds for ANY `R_A, R_B ∈ O(D)` (without assuming
  Procrustes optimality; SVD Procrustes global optimality is formalized in `PlatonicProcrustes`).
  `orthoProjector_grassmann_transfer_bound` is non-vacuous if and only if `r ≤ D`
  (`orthoProjector_nonvacuity_witness`).
- Internal `lemma` helpers (`dot_*`, `normSq_*`, `frobSq_nonneg`, `frobSq_add`,
  `uniformityEnergy_update_poly`, etc.) are unregistered; all 26 headline `theorem` declarations
  and witnesses listed above are registered 1-to-1 with `NodeMeta` and verified with `#print axioms`.
- `NodeMeta.imports := []` follows `Foundation/Meta.lean` (zero external/empirical imports).
-/
import Mathlib
import Foundation.Meta

namespace Foundation.Rung0.ZeroNNFrontier

open Foundation.Meta Finset Matrix
open scoped BigOperators

/-! ## 0. Core Finite-Dimensional Euclidean & Matrix Primitives -/

section CorePrimitives

/-- Standard Euclidean inner product on `Fin D → ℝ`. -/
def dot {D : ℕ} (u v : Fin D → ℝ) : ℝ :=
  ∑ k : Fin D, u k * v k

/-- Squared Euclidean norm on `Fin D → ℝ`. -/
def normSq {D : ℕ} (u : Fin D → ℝ) : ℝ :=
  dot u u

/-- Frobenius inner product on `m × n` real matrices. -/
def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

/-- Squared Frobenius norm on `m × n` real matrices. -/
def frobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2

/-- Empirical mean vector of a finite ensemble `z : Fin N → Fin D → ℝ`. -/
noncomputable def meanVec {N D : ℕ} (z : Fin N → Fin D → ℝ) : Fin D → ℝ :=
  fun k => (∑ i : Fin N, z i k) / (N : ℝ)

/-- Uncentered empirical second-moment / nematic orientation tensor `(1 / N) ∑_i z_i z_iᵀ`.
*(Note: uncentered; coincides with the centered empirical covariance iff `meanVec z = 0`.)* -/
noncomputable def nematicCov {N D : ℕ} (z : Fin N → Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  fun k l => (∑ i : Fin N, z i k * z i l) / (N : ℝ)

lemma dot_comm {D : ℕ} (u v : Fin D → ℝ) : dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl fun k _ => mul_comm (u k) (v k)

lemma dot_add_left {D : ℕ} (u v w : Fin D → ℝ) : dot (u + v) w = dot u w + dot v w := by
  unfold dot
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {D : ℕ} (u v w : Fin D → ℝ) : dot u (v + w) = dot u v + dot u w := by
  unfold dot
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left {D : ℕ} (u v w : Fin D → ℝ) : dot (u - v) w = dot u w - dot v w := by
  unfold dot
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {D : ℕ} (u v w : Fin D → ℝ) : dot u (v - w) = dot u v - dot u w := by
  unfold dot
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul_left {D : ℕ} (c : ℝ) (u v : Fin D → ℝ) : dot (c • u) v = c * dot u v := by
  unfold dot
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

lemma dot_smul_right {D : ℕ} (c : ℝ) (u v : Fin D → ℝ) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma normSq_eq_sum_sq {D : ℕ} (u : Fin D → ℝ) : normSq u = ∑ k : Fin D, (u k) ^ 2 := by
  unfold normSq dot
  refine Finset.sum_congr rfl fun k _ => (sq (u k)).symm

lemma normSq_nonneg {D : ℕ} (u : Fin D → ℝ) : 0 ≤ normSq u := by
  rw [normSq_eq_sum_sq]
  exact Finset.sum_nonneg fun k _ => sq_nonneg (u k)

lemma normSq_eq_zero_iff {D : ℕ} (u : Fin D → ℝ) : normSq u = 0 ↔ u = 0 := by
  rw [normSq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k))]
  constructor
  · intro h
    funext k
    exact sq_eq_zero_iff.mp (h k (Finset.mem_univ k))
  · intro h k _
    rw [h, Pi.zero_apply]
    norm_num

lemma normSq_smul {D : ℕ} (c : ℝ) (u : Fin D → ℝ) : normSq (c • u) = c ^ 2 * normSq u := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right]
  ring

lemma normSq_add {D : ℕ} (u v : Fin D → ℝ) :
    normSq (u + v) = normSq u + 2 * dot u v + normSq v := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm v u]
  ring

lemma normSq_sub {D : ℕ} (u v : Fin D → ℝ) :
    normSq (u - v) = normSq u - 2 * dot u v + normSq v := by
  unfold normSq
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm v u]
  ring

lemma dot_sq_le_normSq_mul_normSq {D : ℕ} (u v : Fin D → ℝ) :
    (dot u v) ^ 2 ≤ normSq u * normSq v := by
  rw [dot, normSq_eq_sum_sq, normSq_eq_sum_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

lemma frobSq_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobSq M := by
  unfold frobSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (M i j)

lemma frobSq_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : frobSq M = 0 ↔ M = 0 := by
  unfold frobSq
  constructor
  · intro h
    have houter :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg (M i j))).mp h
    ext i j
    have hinner :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg (M i j'))).mp
        (houter i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hinner
  · intro h
    subst h
    simp

lemma frobSq_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : frobSq (-M) = frobSq M := by
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

lemma frobSq_sub_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A - B) = frobSq (B - A) := by
  have h : A - B = -(B - A) := by abel
  rw [h, frobSq_neg]

lemma frobSq_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A + B) = frobSq A + 2 * frobInner A B + frobSq B := by
  unfold frobSq frobInner
  have hpt : ∀ i j, (A i j + B i j) ^ 2 = (A i j) ^ 2 + 2 * (A i j * B i j) + (B i j) ^ 2 :=
    fun i j => by ring
  simp_rw [Matrix.add_apply, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma frobInner_sq_le_frobSq_mul_frobSq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (frobInner A B) ^ 2 ≤ frobSq A * frobSq B := by
  have h1 : frobInner A B = ∑ p : Fin m × Fin n, A p.1 p.2 * B p.1 p.2 := by
    unfold frobInner
    rw [Fintype.sum_prod_type]
  have h2 : frobSq A = ∑ p : Fin m × Fin n, (A p.1 p.2) ^ 2 := by
    unfold frobSq
    rw [Fintype.sum_prod_type]
  have h3 : frobSq B = ∑ p : Fin m × Fin n, (B p.1 p.2) ^ 2 := by
    unfold frobSq
    rw [Fintype.sum_prod_type]
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin m × Fin n => A p.1 p.2) (fun p : Fin m × Fin n => B p.1 p.2)

lemma frobSq_eq_trace_transpose_mul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    frobSq X = Matrix.trace (Xᵀ * X) := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma frobSq_eq_trace_mul_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    frobSq X = Matrix.trace (X * Xᵀ) := by
  rw [frobSq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

lemma nematicCov_transpose {N D : ℕ} (z : Fin N → Fin D → ℝ) :
    (nematicCov z)ᵀ = nematicCov z := by
  ext k l
  simp only [Matrix.transpose_apply, nematicCov]
  congr 1
  refine Finset.sum_congr rfl fun i _ => mul_comm (z i l) (z i k)

lemma trace_nematicCov_eq_mean_normSq {N D : ℕ} (z : Fin N → Fin D → ℝ) :
    ∑ k : Fin D, nematicCov z k k = (∑ i : Fin N, normSq (z i)) / (N : ℝ) := by
  simp only [nematicCov, normSq, dot, ← Finset.sum_div]
  congr 1
  exact Finset.sum_comm

end CorePrimitives

/-! ## 1. Theorem Family 1 — Second-Order Spherical Moment Expansion & Nematic Uniformity -/

section TheoremFamily1

/-- **Theorem 1a — Second-Order Pairwise Kernel Moment Expansion = Mean + Uncentered Nematic Tensor.**
For any nonempty finite ensemble `z : Fin N → Fin D → ℝ` (`0 < N`) and inverse temperature
`β : ℝ`, the double-averaged quadratic Taylor polynomial of `exp(β ⟨z_i, z_j⟩)` equals
identically `1 + β ‖meanVec z‖² + (β² / 2) ‖nematicCov z‖_F²`.
*(Exact algebraic identity for the second-order moment truncation; holds for all `z`, not only
unit-sphere ensembles. The second cumulant of `log E[e^{β ⟨z_i, z_j⟩}]` is `‖M₂‖_F² - ‖μ‖⁴` and
the log-sum-exp InfoNCE quadratic term is `‖M₂‖_F² - μᵀ M₂ μ`; both coincide with `‖M₂‖_F²`
iff `meanVec z = 0`.)* -/
theorem infonce_second_order_eq_mean_plus_nematic
    {N D : ℕ} (hN : 0 < N) (z : Fin N → Fin D → ℝ) (β : ℝ) :
    (1 / ((N : ℝ) ^ 2)) *
        ∑ i : Fin N, ∑ j : Fin N,
          (1 + β * dot (z i) (z j) + (β ^ 2 / 2) * (dot (z i) (z j)) ^ 2) =
      1 + β * normSq (meanVec z) + (β ^ 2 / 2) * frobSq (nematicCov z) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hN2 : ((N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hN0
  -- Term 0: double average of 1 equals 1
  have h0 : (1 / ((N : ℝ) ^ 2)) * ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hN0]
  -- Term 1: double average of dot (z i) (z j) equals normSq (meanVec z)
  have h1 : (1 / ((N : ℝ) ^ 2)) * ∑ i : Fin N, ∑ j : Fin N, dot (z i) (z j) =
      normSq (meanVec z) := by
    have hsum : (∑ i : Fin N, ∑ j : Fin N, dot (z i) (z j)) =
        ∑ k : Fin D, (∑ i : Fin N, z i k) * (∑ j : Fin N, z j k) := by
      unfold dot
      calc
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin D, z i k * z j k
            = ∑ i : Fin N, ∑ k : Fin D, ∑ j : Fin N, z i k * z j k := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin D, ∑ i : Fin N, ∑ j : Fin N, z i k * z j k := Finset.sum_comm
        _ = ∑ k : Fin D, (∑ i : Fin N, z i k) * (∑ j : Fin N, z j k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hsum, Finset.mul_sum]
    unfold normSq dot meanVec
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hN0]
  -- Term 2: double average of (dot (z i) (z j))² equals frobSq (nematicCov z)
  have h2 : (1 / ((N : ℝ) ^ 2)) * ∑ i : Fin N, ∑ j : Fin N, (dot (z i) (z j)) ^ 2 =
      frobSq (nematicCov z) := by
    have hsq : ∀ i j : Fin N,
        (dot (z i) (z j)) ^ 2 =
          ∑ k : Fin D, ∑ l : Fin D, (z i k * z i l) * (z j k * z j l) := by
      intro i j
      rw [sq, dot, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hsum : (∑ i : Fin N, ∑ j : Fin N, (dot (z i) (z j)) ^ 2) =
        ∑ k : Fin D, ∑ l : Fin D, (∑ i : Fin N, z i k * z i l) ^ 2 := by
      simp_rw [hsq]
      calc
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin D, ∑ l : Fin D, (z i k * z i l) * (z j k * z j l)
            = ∑ i : Fin N, ∑ k : Fin D, ∑ j : Fin N, ∑ l : Fin D,
                (z i k * z i l) * (z j k * z j l) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin D, ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin D,
              (z i k * z i l) * (z j k * z j l) := Finset.sum_comm
        _ = ∑ k : Fin D, ∑ i : Fin N, ∑ l : Fin D, ∑ j : Fin N,
              (z i k * z i l) * (z j k * z j l) := by
                refine Finset.sum_congr rfl fun k _ =>
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin D, ∑ l : Fin D, ∑ i : Fin N, ∑ j : Fin N,
              (z i k * z i l) * (z j k * z j l) := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k : Fin D, ∑ l : Fin D, (∑ i : Fin N, z i k * z i l) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hsum, Finset.mul_sum]
    unfold frobSq nematicCov
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp [hN0]
  -- Combine all three terms
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin N,
          (1 + β * dot (z i) (z j) + (β ^ 2 / 2) * (dot (z i) (z j)) ^ 2)) =
        (∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ)) +
        β * (∑ i : Fin N, ∑ j : Fin N, dot (z i) (z j)) +
        (β ^ 2 / 2) * (∑ i : Fin N, ∑ j : Fin N, (dot (z i) (z j)) ^ 2) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  calc
    (1 / ((N : ℝ) ^ 2)) *
        ((∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ)) +
          β * (∑ i : Fin N, ∑ j : Fin N, dot (z i) (z j)) +
          (β ^ 2 / 2) * (∑ i : Fin N, ∑ j : Fin N, (dot (z i) (z j)) ^ 2))
        = ((1 / ((N : ℝ) ^ 2)) * ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ)) +
          β * ((1 / ((N : ℝ) ^ 2)) * ∑ i : Fin N, ∑ j : Fin N, dot (z i) (z j)) +
          (β ^ 2 / 2) * ((1 / ((N : ℝ) ^ 2)) *
            ∑ i : Fin N, ∑ j : Fin N, (dot (z i) (z j)) ^ 2) := by ring
    _ = 1 + β * normSq (meanVec z) + (β ^ 2 / 2) * frobSq (nematicCov z) := by
          rw [h0, h1, h2]

/-- **Exact Traceless Nematic Q-Tensor Pythagorean Decomposition.**
For ALL `D : ℕ` (including `D = 0`, where both sides vanish) and ANY square matrix
`M : Matrix (Fin D) (Fin D) ℝ`, letting `tr := ∑ k, M k k`,
  `frobSq M = tr² / D + frobSq (M - (tr / D) • 1)`. -/
theorem frobSq_traceless_pythagorean
    {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    let tr : ℝ := ∑ k : Fin D, M k k
    frobSq M =
      tr ^ 2 / (D : ℝ) +
        frobSq (M - (tr / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ)) := by
  intro tr
  by_cases hD : D = 0
  · subst hD
    simp [tr, frobSq]
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  set c : ℝ := tr / (D : ℝ)
  have hexp :
      frobSq (M - c • (1 : Matrix (Fin D) (Fin D) ℝ)) =
        frobSq M - 2 * c * tr + c ^ 2 * (D : ℝ) := by
    unfold frobSq
    have hpt : ∀ k l : Fin D,
        ((M - c • (1 : Matrix (Fin D) (Fin D) ℝ)) k l) ^ 2 =
          (M k l) ^ 2 - 2 * c * (if k = l then M k k else 0) +
          c ^ 2 * (if k = l then (1 : ℝ) else 0) := by
      intro k l
      by_cases hkl : k = l
      · subst hkl
        simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq]
        ring
      · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hkl, hkl]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htr_sum : (∑ k : Fin D, ∑ l : Fin D, if k = l then M k k else (0 : ℝ)) = tr := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    have hone_sum : (∑ k : Fin D, ∑ l : Fin D, if k = l then (1 : ℝ) else 0) = (D : ℝ) := by
      simp
    rw [htr_sum, hone_sum]
  rw [hexp]
  dsimp only [c]
  field_simp [hD0]
  ring

/-- **Theorem 1b (General Trace Identity & Cauchy–Schwarz Lower Bound on `nematicCov`).**
For ALL `N, D : ℕ` and any ensemble `z : Fin N → Fin D → ℝ`:
1. `∑ k : Fin D, nematicCov z k k = (∑ i : Fin N, normSq (z i)) / N`;
2. `(∑ k : Fin D, nematicCov z k k)² ≤ D · frobSq (nematicCov z)`.
*(Holds unconditionally including `D = 0` and `N = 0`.)* -/
theorem nematic_cov_frobSq_lower_bound
    {N D : ℕ} (z : Fin N → Fin D → ℝ) :
    (∑ k : Fin D, nematicCov z k k = (∑ i : Fin N, normSq (z i)) / (N : ℝ)) ∧
    (∑ k : Fin D, nematicCov z k k) ^ 2 ≤ (D : ℝ) * frobSq (nematicCov z) := by
  refine ⟨trace_nematicCov_eq_mean_normSq z, ?_⟩
  have hcs :
      (∑ k : Fin D, (1 : ℝ) * nematicCov z k k) ^ 2 ≤
        (∑ _k : Fin D, (1 : ℝ) ^ 2) * (∑ k : Fin D, (nematicCov z k k) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun k => nematicCov z k k)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hdiag_le :
      (∑ k : Fin D, (nematicCov z k k) ^ 2) ≤ frobSq (nematicCov z) := by
    unfold frobSq
    refine Finset.sum_le_sum fun k _ => ?_
    exact Finset.single_le_sum (fun l _ => sq_nonneg (nematicCov z k l)) (Finset.mem_univ k)
  have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  exact le_trans hcs (mul_le_mul_of_nonneg_left hdiag_le hD_nonneg)

/-- **Theorem 1b Corollary — Unit-Sphere Nematic Isotropy Bound & Exact Equilibrium Iff.**
When `0 < N` and every vector lies on the unit sphere (`∀ i, normSq (z i) = 1`):
1. `0 < D` is derived automatically (no redundant dimension hypothesis);
2. `∑ k, nematicCov z k k = 1`;
3. `frobSq (nematicCov z) = 1 / D + frobSq (nematicCov z - (1 / D) • 1)`;
4. `1 / D ≤ frobSq (nematicCov z)`;
5. Equality `frobSq (nematicCov z) = 1 / D` holds IF AND ONLY IF `nematicCov z = (1 / D) • 1`
   (the isotropic spherical equilibrium). -/
theorem unit_sphere_nematic_isotropy_bound
    {N D : ℕ} (hN : 0 < N) (z : Fin N → Fin D → ℝ)
    (hz : ∀ i : Fin N, normSq (z i) = 1) :
    0 < D ∧
    (∑ k : Fin D, nematicCov z k k) = 1 ∧
    frobSq (nematicCov z) =
      1 / (D : ℝ) +
        frobSq (nematicCov z - (1 / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ)) ∧
    1 / (D : ℝ) ≤ frobSq (nematicCov z) ∧
    (frobSq (nematicCov z) = 1 / (D : ℝ) ↔
      nematicCov z = (1 / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ)) := by
  have hD : 0 < D := by
    by_contra h0
    have hD0 : D = 0 := by omega
    subst hD0
    have h1 := hz ⟨0, hN⟩
    simp [normSq, dot] at h1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have htr : ∑ k : Fin D, nematicCov z k k = 1 := by
    rw [trace_nematicCov_eq_mean_normSq]
    simp_rw [hz]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hN0
  have hpyth := frobSq_traceless_pythagorean (nematicCov z)
  dsimp only at hpyth
  rw [htr, one_pow] at hpyth
  have hQ_nonneg :
      0 ≤ frobSq (nematicCov z - (1 / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ)) :=
    frobSq_nonneg _
  have hlb : 1 / (D : ℝ) ≤ frobSq (nematicCov z) := by linarith
  have hiff :
      frobSq (nematicCov z) = 1 / (D : ℝ) ↔
        nematicCov z = (1 / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ) := by
    constructor
    · intro heq
      have hQ0 :
          frobSq (nematicCov z - (1 / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ)) = 0 := by
        linarith
      exact sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp hQ0)
    · intro hmat
      rw [hpyth, hmat, sub_self, (frobSq_eq_zero_iff (0 : Matrix (Fin D) (Fin D) ℝ)).mpr rfl,
        add_zero]
  exact ⟨hD, htr, hpyth, hlb, hiff⟩

/-- **Rank Lower Bound for Isotropic Second-Moment Equilibrium (`D ≤ N`).**
Any ensemble `z : Fin N → Fin D → ℝ` attaining the isotropic second-moment tensor
`nematicCov z = (1 / D) • 1` must span `ℝ^D` and therefore satisfies `D ≤ N`. -/
theorem isotropic_nematicCov_requires_card_ge_dim
    {N D : ℕ} (z : Fin N → Fin D → ℝ)
    (hiso : nematicCov z = (1 / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ)) :
    D ≤ N := by
  by_cases hD0 : D = 0
  · subst hD0; exact Nat.zero_le N
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
  -- The linear map `c ↦ ∑_i c_i z_i` is surjective onto `Fin D → ℝ`.
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin D → ℝ) := Matrix.mulVecLin (Matrix.of z)ᵀ
  have hsurj : LinearMap.range T = ⊤ := by
    rw [eq_top_iff]
    intro v _
    refine ⟨fun i : Fin N => ((D : ℝ) * dot (z i) v) / (N : ℝ), ?_⟩
    funext k
    change ∑ i : Fin N, z i k * (((D : ℝ) * dot (z i) v) / (N : ℝ)) = v k
    have hrewrite :
        (∑ i : Fin N, z i k * (((D : ℝ) * dot (z i) v) / (N : ℝ))) =
          (D : ℝ) * ∑ l : Fin D, nematicCov z k l * v l := by
      simp only [nematicCov, dot, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hrewrite, hiso]
    have hpt : ∀ l : Fin D,
        (((1 / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ)) k l) * v l =
          if k = l then (1 / (D : ℝ)) * v k else 0 := by
      intro l
      by_cases hkl : k = l
      · subst hkl
        simp [Matrix.smul_apply, Matrix.one_apply_eq]
      · simp [Matrix.smul_apply, Matrix.one_apply_ne hkl, hkl]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp [hD_ne]
  have hle : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (Fin N → ℝ) :=
    LinearMap.finrank_range_le T
  rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
  exact hle

/-- **Concrete Non-Vacuity & Global Minimum Witness for Family 1 (`N = 2 D`, Antipodal Basis).**
For EVERY `0 < D`, placing the `2 D` antipodal standard-basis vectors `±e_k` on `S^{D-1}`
simultaneously satisfies `∀ i, normSq (z i) = 1`, `meanVec z = 0`, and
`nematicCov z = (1 / D) • 1` (`frobSq (nematicCov z) = 1 / D`). For every `β ≥ 0`, this
ensemble attains the global unit-sphere lower bound `1 + (β² / 2) * (1 / D)` of the
second-order InfoNCE kernel polynomial across ALL nonempty unit ensembles `w : Fin N → Fin D → ℝ`. -/
theorem antipodal_basis_isotropic_equilibrium_witness
    {D : ℕ} (hD : 0 < D) :
    ∃ z : Fin (2 * D) → Fin D → ℝ,
      (∀ i, normSq (z i) = 1) ∧
      meanVec z = 0 ∧
      nematicCov z = (1 / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ) ∧
      frobSq (nematicCov z) = 1 / (D : ℝ) ∧
      (∀ (β : ℝ), 0 ≤ β →
        (1 / (((2 * D : ℕ) : ℝ) ^ 2)) *
            ∑ i : Fin (2 * D), ∑ j : Fin (2 * D),
              (1 + β * dot (z i) (z j) + (β ^ 2 / 2) * (dot (z i) (z j)) ^ 2) =
          1 + (β ^ 2 / 2) * (1 / (D : ℝ)) ∧
        ∀ {N : ℕ} (_hN : 0 < N) (w : Fin N → Fin D → ℝ),
          (∀ i, normSq (w i) = 1) →
          1 + (β ^ 2 / 2) * (1 / (D : ℝ)) ≤
            (1 / ((N : ℝ) ^ 2)) *
              ∑ i : Fin N, ∑ j : Fin N,
                (1 + β * dot (w i) (w j) + (β ^ 2 / 2) * (dot (w i) (w j)) ^ 2)) := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have h2D : 0 < 2 * D := by omega
  let e : Fin D → Fin D → ℝ := fun k l => if k = l then 1 else 0
  let z : Fin (2 * D) → Fin D → ℝ := fun i l =>
    if h : i.val < D then e ⟨i.val, h⟩ l else -e ⟨i.val - D, by omega⟩ l
  -- Helper: split a sum over `Fin (2 * D)` into the first `D` and second `D` indices.
  have hsplit : ∀ f : Fin (2 * D) → ℝ,
      (∑ i : Fin (2 * D), f i) =
        (∑ k : Fin D, f ⟨k.val, by omega⟩) + (∑ k : Fin D, f ⟨k.val + D, by omega⟩) := by
    intro f
    have h1 : (∑ i : Fin (2 * D), f i) = ∑ i ∈ Finset.range (2 * D),
        if h : i < 2 * D then f ⟨i, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < 2 * D then f ⟨i, h⟩ else 0)]
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    have hrange : Finset.range (2 * D) = Finset.range (D + D) := by rw [two_mul]
    rw [h1, hrange, Finset.sum_range_add]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by
        have hk : k.val < 2 * D := by omega
        simp [hk]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by
        have hk : D + k.val < 2 * D := by omega
        simp only [hk, ↓reduceDIte]
        congr 1
        ext
        simp [Nat.add_comm]
  have hz_unit : ∀ i : Fin (2 * D), normSq (z i) = 1 := by
    intro i
    rw [normSq_eq_sum_sq]
    by_cases hi : i.val < D
    · simp only [z, hi, ↓reduceDIte, e]
      have : ∀ l : Fin D, (if (⟨i.val, hi⟩ : Fin D) = l then (1 : ℝ) else 0) ^ 2 =
          if (⟨i.val, hi⟩ : Fin D) = l then 1 else 0 := fun l => by split_ifs <;> norm_num
      simp_rw [this]
      simp
    · simp only [z, hi, ↓reduceDIte, e]
      have : ∀ l : Fin D, (-(if (⟨i.val - D, by omega⟩ : Fin D) = l then (1 : ℝ) else 0)) ^ 2 =
          if (⟨i.val - D, by omega⟩ : Fin D) = l then 1 else 0 := fun l => by split_ifs <;> norm_num
      simp_rw [this]
      simp
  have hz_mean : meanVec z = 0 := by
    funext l
    simp only [meanVec, Pi.zero_apply]
    have hnum : (∑ i : Fin (2 * D), z i l) = 0 := by
      rw [hsplit]
      have ha : (∑ k : Fin D, z ⟨k.val, by omega⟩ l) = ∑ k : Fin D, e k l := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [z, k.isLt]
      have hb : (∑ k : Fin D, z ⟨k.val + D, by omega⟩ l) = -(∑ k : Fin D, e k l) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hnot : ¬ (k.val + D < D) := by omega
        simp only [z, hnot, ↓reduceDIte]
        have hsub : (⟨k.val + D - D, by omega⟩ : Fin D) = k := by
          ext; simp
        rw [hsub]
      rw [ha, hb, add_neg_cancel]
    rw [hnum, zero_div]
  have hz_cov : nematicCov z = (1 / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ) := by
    ext k l
    simp only [nematicCov, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hnum : (∑ i : Fin (2 * D), z i k * z i l) = 2 * (if k = l then (1 : ℝ) else 0) := by
      rw [hsplit]
      have ha : (∑ j : Fin D, z ⟨j.val, by omega⟩ k * z ⟨j.val, by omega⟩ l) =
          if k = l then (1 : ℝ) else 0 := by
        have hpt : ∀ j : Fin D, z ⟨j.val, by omega⟩ k * z ⟨j.val, by omega⟩ l =
            if j = k then (if j = l then (1 : ℝ) else 0) else 0 := by
          intro j
          simp only [z, j.isLt, ↓reduceDIte, e]
          split_ifs <;> norm_num
        simp_rw [hpt]
        simp
      have hb : (∑ j : Fin D, z ⟨j.val + D, by omega⟩ k * z ⟨j.val + D, by omega⟩ l) =
          if k = l then (1 : ℝ) else 0 := by
        have hpt : ∀ j : Fin D, z ⟨j.val + D, by omega⟩ k * z ⟨j.val + D, by omega⟩ l =
            if j = k then (if j = l then (1 : ℝ) else 0) else 0 := by
          intro j
          have hnot : ¬ (j.val + D < D) := by omega
          have hsub : (⟨j.val + D - D, by omega⟩ : Fin D) = j := by ext; simp
          simp only [z, hnot, ↓reduceDIte, hsub, e]
          split_ifs <;> norm_num
        simp_rw [hpt]
        simp
      rw [ha, hb]
      ring
    rw [hnum, Nat.cast_mul, Nat.cast_ofNat]
    split_ifs <;> field_simp [hD0]
  have hz_frob : frobSq (nematicCov z) = 1 / (D : ℝ) :=
    ((unit_sphere_nematic_isotropy_bound h2D z hz_unit).2.2.2.2).mpr hz_cov
  refine ⟨z, hz_unit, hz_mean, hz_cov, hz_frob, ?_⟩
  intro β hβ
  refine ⟨?_, ?_⟩
  · rw [infonce_second_order_eq_mean_plus_nematic h2D z β, hz_mean, hz_frob]
    have h0 : normSq (0 : Fin D → ℝ) = 0 := (normSq_eq_zero_iff 0).mpr rfl
    rw [h0, mul_zero, add_zero]
  · intro N hN w hw
    rw [infonce_second_order_eq_mean_plus_nematic hN w β]
    have hm : 0 ≤ β * normSq (meanVec w) := mul_nonneg hβ (normSq_nonneg _)
    have hc : 1 / (D : ℝ) ≤ frobSq (nematicCov w) :=
      (unit_sphere_nematic_isotropy_bound hN w hw).2.2.2.1
    have hb2 : 0 ≤ β ^ 2 / 2 := by positivity
    nlinarith

/-- Uniformity energy functional:
  `Φ(z) = (γ_m / 2) ‖meanVec z‖² + (γ_nem / 4) ‖nematicCov z‖_F²`.
Its single-site gradient with respect to site `i₀` is
`(1 / N) (γ_m • meanVec z + γ_nem • (nematicCov z) z_{i₀})`; `-∇Φ` is uniformity-promoting
(repulsive) when `γ_m, γ_nem ≥ 0`. -/
noncomputable def uniformityEnergy {N D : ℕ} (γ_m γ_nem : ℝ) (z : Fin N → Fin D → ℝ) : ℝ :=
  (γ_m / 2) * normSq (meanVec z) + (γ_nem / 4) * frobSq (nematicCov z)

/-- Exact all-orders polynomial expansion of `uniformityEnergy` under single-site perturbation
`z i₀ ↦ z i₀ + ε • δ` (unregistered helper backing `nematic_mean_uniformity_directional_deriv`). -/
lemma uniformityEnergy_update_poly
    {N D : ℕ} (γ_m γ_nem : ℝ) (z : Fin N → Fin D → ℝ) (i₀ : Fin N) (δ : Fin D → ℝ) :
    ∃ c₂ c₃ c₄ : ℝ, ∀ ε : ℝ,
      uniformityEnergy γ_m γ_nem (Function.update z i₀ (z i₀ + ε • δ)) =
        uniformityEnergy γ_m γ_nem z +
          ((1 / (N : ℝ)) *
            dot (γ_m • meanVec z + γ_nem • Matrix.mulVec (nematicCov z) (z i₀)) δ) * ε +
          c₂ * ε ^ 2 + c₃ * ε ^ 3 + c₄ * ε ^ 4 := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  -- Step 1: exact update formula for `meanVec`
  have hmean : ∀ (ε : ℝ) (k : Fin D),
      meanVec (Function.update z i₀ (z i₀ + ε • δ)) k =
        meanVec z k + (δ k / (N : ℝ)) * ε := by
    intro ε k
    unfold meanVec
    have hsum : (∑ i : Fin N, Function.update z i₀ (z i₀ + ε • δ) i k) =
        (∑ i : Fin N, z i k) + ε * δ k := by
      have hdiff :
          (∑ i : Fin N, Function.update z i₀ (z i₀ + ε • δ) i k) - (∑ i : Fin N, z i k) =
            ε * δ k := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ i : Fin N,
            Function.update z i₀ (z i₀ + ε • δ) i k - z i k =
              if i = i₀ then ε * δ k else 0 := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi]
        simp_rw [hpt]
        simp
      linarith
    rw [hsum]
    field_simp [hN0]
  have hnorm_mean : ∀ ε : ℝ,
      normSq (meanVec (Function.update z i₀ (z i₀ + ε • δ))) =
        normSq (meanVec z) +
          (2 / (N : ℝ)) * dot (meanVec z) δ * ε +
          (normSq δ / ((N : ℝ) ^ 2)) * ε ^ 2 := by
    intro ε
    rw [normSq_eq_sum_sq, normSq_eq_sum_sq, normSq_eq_sum_sq]
    unfold dot
    simp_rw [hmean]
    have hpt : ∀ k : Fin D,
        (meanVec z k + δ k / (N : ℝ) * ε) ^ 2 =
          (meanVec z k) ^ 2 + (2 / (N : ℝ)) * (meanVec z k * δ k) * ε +
            ((δ k) ^ 2 / ((N : ℝ) ^ 2)) * ε ^ 2 := by
      intro k; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
  -- Step 2: exact update formula for `nematicCov`
  let A : Matrix (Fin D) (Fin D) ℝ :=
    fun k l => (z i₀ k * δ l + δ k * z i₀ l) / (N : ℝ)
  let B : Matrix (Fin D) (Fin D) ℝ :=
    fun k l => (δ k * δ l) / (N : ℝ)
  have hcov : ∀ (ε : ℝ) (k l : Fin D),
      nematicCov (Function.update z i₀ (z i₀ + ε • δ)) k l =
        nematicCov z k l + A k l * ε + B k l * ε ^ 2 := by
    intro ε k l
    unfold nematicCov
    have hsum :
        (∑ i : Fin N, Function.update z i₀ (z i₀ + ε • δ) i k *
            Function.update z i₀ (z i₀ + ε • δ) i l) =
          (∑ i : Fin N, z i k * z i l) +
            (z i₀ k * δ l + δ k * z i₀ l) * ε + (δ k * δ l) * ε ^ 2 := by
      have hdiff :
          (∑ i : Fin N, Function.update z i₀ (z i₀ + ε • δ) i k *
              Function.update z i₀ (z i₀ + ε • δ) i l) -
            (∑ i : Fin N, z i k * z i l) =
            (z i₀ k * δ l + δ k * z i₀ l) * ε + (δ k * δ l) * ε ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ i : Fin N,
            Function.update z i₀ (z i₀ + ε • δ) i k *
                Function.update z i₀ (z i₀ + ε • δ) i l -
              z i k * z i l =
              if i = i₀ then (z i₀ k * δ l + δ k * z i₀ l) * ε + (δ k * δ l) * ε ^ 2 else 0 := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp; ring
          · simp [hi]
        simp_rw [hpt]
        simp
      linarith
    rw [hsum]
    dsimp only [A, B]
    field_simp [hN0]
  -- Step 3: simplify linear term `2 * frobInner (nematicCov z) A` using symmetry of `nematicCov z`
  have hlin_cov :
      2 * frobInner (nematicCov z) A =
        (4 / (N : ℝ)) * dot (Matrix.mulVec (nematicCov z) (z i₀)) δ := by
    have hsym : ∀ k l : Fin D, nematicCov z k l = nematicCov z l k := by
      intro k l
      have h := congrFun (congrFun (nematicCov_transpose z) l) k
      simpa [Matrix.transpose_apply] using h
    have hinner :
        frobInner (nematicCov z) A =
          (2 / (N : ℝ)) * dot (Matrix.mulVec (nematicCov z) (z i₀)) δ := by
      unfold frobInner
      dsimp only [A]
      have hpt : ∀ k l : Fin D,
          nematicCov z k l * ((z i₀ k * δ l + δ k * z i₀ l) / (N : ℝ)) =
            (1 / (N : ℝ)) * (nematicCov z k l * z i₀ k * δ l) +
            (1 / (N : ℝ)) * (nematicCov z k l * z i₀ l * δ k) := by
        intro k l; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have ht1 :
          (∑ k : Fin D, ∑ l : Fin D, nematicCov z k l * z i₀ k * δ l) =
            dot (Matrix.mulVec (nematicCov z) (z i₀)) δ := by
        rw [Finset.sum_comm]
        unfold dot
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsym k l]
      have ht2 :
          (∑ k : Fin D, ∑ l : Fin D, nematicCov z k l * z i₀ l * δ k) =
            dot (Matrix.mulVec (nematicCov z) (z i₀)) δ := by
        unfold dot
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      rw [ht1, ht2]
      ring
    rw [hinner]
    ring
  have hfrob_cov : ∀ ε : ℝ,
      frobSq (nematicCov (Function.update z i₀ (z i₀ + ε • δ))) =
        frobSq (nematicCov z) +
          (4 / (N : ℝ)) * dot (Matrix.mulVec (nematicCov z) (z i₀)) δ * ε +
          (frobSq A + 2 * frobInner (nematicCov z) B) * ε ^ 2 +
          (2 * frobInner A B) * ε ^ 3 +
          (frobSq B) * ε ^ 4 := by
    intro ε
    rw [← hlin_cov]
    unfold frobSq frobInner
    simp_rw [hcov]
    have hpt : ∀ k l : Fin D,
        (nematicCov z k l + A k l * ε + B k l * ε ^ 2) ^ 2 =
          (nematicCov z k l) ^ 2 +
            (2 * (nematicCov z k l * A k l)) * ε +
            ((A k l) ^ 2 + 2 * (nematicCov z k l * B k l)) * ε ^ 2 +
            (2 * (A k l * B k l)) * ε ^ 3 +
            ((B k l) ^ 2) * ε ^ 4 := fun k l => by ring
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  refine ⟨(γ_m / 2) * (normSq δ / ((N : ℝ) ^ 2)) +
            (γ_nem / 4) * (frobSq A + 2 * frobInner (nematicCov z) B),
          (γ_nem / 4) * (2 * frobInner A B),
          (γ_nem / 4) * frobSq B, ?_⟩
  intro ε
  unfold uniformityEnergy
  rw [hnorm_mean ε, hfrob_cov ε, dot_add_left, dot_smul_left, dot_smul_left]
  ring

/-- **Theorem 1c — Exact Single-Site Directional Derivative of the Uniformity Energy.**
Perturbing a single site `z i₀` (`i₀ : Fin N`, which itself ensures `0 < N`) along
`ε ↦ z i₀ + ε • δ` has exact derivative at `ε = 0` equal to:
  `(1 / N) · ⟨γ_m • meanVec z + γ_nem • (nematicCov z) z_{i₀}, δ⟩`
for arbitrary real weights `γ_m, γ_nem : ℝ` (matching `∇_{z_{i₀}} Φ`; `-∇Φ` is a repulsive
uniformity-promoting descent direction when `γ_m, γ_nem ≥ 0`). -/
theorem nematic_mean_uniformity_directional_deriv
    {N D : ℕ} (γ_m γ_nem : ℝ) (z : Fin N → Fin D → ℝ) (i₀ : Fin N) (δ : Fin D → ℝ) :
    HasDerivAt
      (fun ε : ℝ => uniformityEnergy γ_m γ_nem (Function.update z i₀ (z i₀ + ε • δ)))
      ((1 / (N : ℝ)) *
        dot (γ_m • meanVec z + γ_nem • Matrix.mulVec (nematicCov z) (z i₀)) δ)
      0 := by
  obtain ⟨c₂, c₃, c₄, hpoly⟩ := uniformityEnergy_update_poly γ_m γ_nem z i₀ δ
  set c₀ : ℝ := uniformityEnergy γ_m γ_nem z
  set c₁ : ℝ :=
    (1 / (N : ℝ)) *
      dot (γ_m • meanVec z + γ_nem • Matrix.mulVec (nematicCov z) (z i₀)) δ
  have hfun :
      (fun ε : ℝ => uniformityEnergy γ_m γ_nem (Function.update z i₀ (z i₀ + ε • δ))) =
        fun ε : ℝ => c₀ + c₁ * ε + c₂ * ε ^ 2 + c₃ * ε ^ 3 + c₄ * ε ^ 4 :=
    funext hpoly
  rw [hfun]
  have hd0 : HasDerivAt (fun _ : ℝ => c₀) 0 0 := hasDerivAt_const 0 c₀
  have hd1 : HasDerivAt (fun ε : ℝ => c₁ * ε) (c₁ * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_mul c₁
  have hd2 : HasDerivAt (fun ε : ℝ => c₂ * ε ^ 2) (c₂ * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂
  have hd3 : HasDerivAt (fun ε : ℝ => c₃ * ε ^ 3) (c₃ * ((3 : ℕ) * (0 : ℝ) ^ (3 - 1))) 0 :=
    (hasDerivAt_pow 3 (0 : ℝ)).const_mul c₃
  have hd4 : HasDerivAt (fun ε : ℝ => c₄ * ε ^ 4) (c₄ * ((4 : ℕ) * (0 : ℝ) ^ (4 - 1))) 0 :=
    (hasDerivAt_pow 4 (0 : ℝ)).const_mul c₄
  have hsum := (((hd0.add hd1).add hd2).add hd3).add hd4
  convert hsum using 1
  norm_num

end TheoremFamily1

/-! ## 2. Theorem Family 2 — Frozen-Bath Online Insertion, Retraction & Nyström Lipschitz Stability -/

section TheoremFamily2

/-- Tangential projection of ambient field `g` onto the tangent hyperplane at `z`:
  `tangProj z g := g - ⟨g, z⟩ z`. -/
def tangProj {D : ℕ} (z g : Fin D → ℝ) : Fin D → ℝ :=
  fun k => g k - dot g z * z k

/-- Unit-sphere retraction along `tangProj z g` with step size `η`:
  `sphereRetract z g η := (z + η • tangProj z g) / √(normSq (z + η • tangProj z g))`. -/
noncomputable def sphereRetract {D : ℕ} (z g : Fin D → ℝ) (η : ℝ) : Fin D → ℝ :=
  let y := z + η • tangProj z g
  (1 / Real.sqrt (normSq y)) • y

/-- Decoupled frozen-bath online update: holds the anchor bath `state.1` identically fixed
while updating only the online query `state.2` via `update_q`. -/
def frozenBathStep {N D : ℕ}
    (update_q : (Fin N → Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ))
    (state : (Fin N → Fin D → ℝ) × (Fin D → ℝ)) :
    (Fin N → Fin D → ℝ) × (Fin D → ℝ) :=
  (state.1, update_q state.1 state.2)

/-- **Theorem 2a — Orthogonality of Tangential Projection on `S^{D-1}`.**
Whenever `normSq z = 1`, `tangProj z g` is orthogonal to `z`. -/
theorem tangProj_orthogonal {D : ℕ} (z g : Fin D → ℝ) (hz : normSq z = 1) :
    dot (tangProj z g) z = 0 := by
  have hdef : tangProj z g = g - dot g z • z := by
    funext k; simp [tangProj]
  rw [hdef, dot_sub_left, dot_smul_left]
  change dot g z - dot g z * normSq z = 0
  rw [hz]
  ring

/-- **Theorem 2b — Nonnegativity & Exact First-Order Lagrange Stationarity on `S^{D-1}`.**
Whenever `normSq z = 1`:
1. `dot g (tangProj z g) = normSq (tangProj z g)`;
2. `0 ≤ dot g (tangProj z g)`;
3. `dot g (tangProj z g) = 0 ↔ tangProj z g = 0`;
4. `tangProj z g = 0 ↔ ∃ lam : ℝ, g = lam • z` (Lagrange multiplier condition `g = λ z`);
5. Multiplier uniqueness: `∀ lam : ℝ, g = lam • z → lam = dot g z`. -/
theorem tangProj_ascent_nonneg {D : ℕ} (z g : Fin D → ℝ) (hz : normSq z = 1) :
    dot g (tangProj z g) = normSq (tangProj z g) ∧
    0 ≤ dot g (tangProj z g) ∧
    (dot g (tangProj z g) = 0 ↔ tangProj z g = 0) ∧
    (tangProj z g = 0 ↔ ∃ lam : ℝ, g = lam • z) ∧
    (∀ lam : ℝ, g = lam • z → lam = dot g z) := by
  have horth : dot (tangProj z g) z = 0 := tangProj_orthogonal z g hz
  have hdecomp : g = tangProj z g + dot g z • z := by
    funext k
    simp [tangProj]
  have hdot : dot g (tangProj z g) = normSq (tangProj z g) := by
    conv_lhs => arg 1; rw [hdecomp]
    rw [dot_add_left, dot_smul_left, dot_comm z (tangProj z g), horth, mul_zero, add_zero]
    rfl
  have hnonneg : 0 ≤ dot g (tangProj z g) := by
    rw [hdot]; exact normSq_nonneg _
  have hzero_iff : dot g (tangProj z g) = 0 ↔ tangProj z g = 0 := by
    rw [hdot]; exact normSq_eq_zero_iff _
  have huniq : ∀ lam : ℝ, g = lam • z → lam = dot g z := by
    intro lam hlam
    rw [hlam, dot_smul_left]
    change lam = lam * normSq z
    rw [hz, mul_one]
  have hlag : tangProj z g = 0 ↔ ∃ lam : ℝ, g = lam • z := by
    constructor
    · intro h0
      refine ⟨dot g z, ?_⟩
      conv_lhs => rw [hdecomp]
      rw [h0, zero_add]
    · rintro ⟨lam, rfl⟩
      funext k
      have hlam : dot (lam • z) z = lam := (huniq lam rfl).symm
      simp [tangProj, hlam]
  exact ⟨hdot, hnonneg, hzero_iff, hlag, huniq⟩

/-- **Theorem 2c-1 — Unconditional Non-Singularity of Tangential Sphere Retraction.**
For ANY unit vector `normSq z = 1`, ANY field `g : Fin D → ℝ`, and ANY step size `η : ℝ`,
  `normSq (z + η • tangProj z g) = 1 + η² * normSq (tangProj z g) ≥ 1 > 0`.
Hence the denominator `√(normSq (z + η • tangProj z g))` is bounded below by `1` and NEVER
vanishes for any step size `η ∈ ℝ`. -/
theorem retraction_normSq_ge_one {D : ℕ} (z g : Fin D → ℝ) (η : ℝ) (hz : normSq z = 1) :
    normSq (z + η • tangProj z g) = 1 + η ^ 2 * normSq (tangProj z g) ∧
    1 ≤ normSq (z + η • tangProj z g) ∧
    0 < normSq (z + η • tangProj z g) := by
  have horth : dot z (tangProj z g) = 0 := by
    rw [dot_comm]; exact tangProj_orthogonal z g hz
  have hnorm : normSq (z + η • tangProj z g) = 1 + η ^ 2 * normSq (tangProj z g) := by
    rw [normSq_add, hz, dot_smul_right, horth, normSq_smul]
    ring
  have hge : 1 ≤ normSq (z + η • tangProj z g) := by
    rw [hnorm]
    have hnn : 0 ≤ η ^ 2 * normSq (tangProj z g) := mul_nonneg (sq_nonneg η) (normSq_nonneg _)
    linarith
  exact ⟨hnorm, hge, by linarith⟩

/-- **Theorem 2c-2 — Exact Unit-Sphere Persistence of `sphereRetract`.**
For ANY unit vector `normSq z = 1`, ANY field `g : Fin D → ℝ`, and ANY step size `η : ℝ`,
  `normSq (sphereRetract z g η) = 1`. -/
theorem retraction_on_sphere {D : ℕ} (z g : Fin D → ℝ) (η : ℝ) (hz : normSq z = 1) :
    normSq (sphereRetract z g η) = 1 := by
  have hpos : 0 < normSq (z + η • tangProj z g) := (retraction_normSq_ge_one z g η hz).2.2
  unfold sphereRetract
  dsimp only
  rw [normSq_smul, one_div, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- **Theorem 2c-3 — First-Order & Bounded-Step Strict Ascent Along `sphereRetract`.**
For ANY unit vector `normSq z = 1` and ANY field `g : Fin D → ℝ`, letting `a := dot g z` and
`s := normSq (tangProj z g)`:
1. Exact all-`η` derivative:
     `HasDerivAt (fun t => dot g (sphereRetract z g t)) (s * (1 - a * η) / (√(1 + η² * s))³) η`;
2. At `η = 0`, the derivative equals `s = normSq (tangProj z g)`, with `0 < s ↔ tangProj z g ≠ 0`;
3. Non-monotonicity on `[0, ∞)` in the non-degenerate positive-alignment regime: whenever
   `0 < a`, `tangProj z g ≠ 0`, and `1 / a < η`, the derivative is STRICTLY NEGATIVE
   (`s * (1 - a * η) / (√(1 + η² * s))³ < 0`), whereas if `tangProj z g = 0` the curve is
   constant `f ≡ a` (`f' ≡ 0`);
4. Sharp finite-step strict-ascent characterization for `tangProj z g ≠ 0` and `0 < η`:
   - if `a ≤ 0`, `dot g z < dot g (sphereRetract z g η)` holds unconditionally for ALL `η > 0`;
   - if `0 < a`, `dot g z < dot g (sphereRetract z g η) ↔ η * (a² - s) < 2 * a`;
   - sufficient bound for all `a ∈ ℝ`: `η * a ≤ 2 → dot g z < dot g (sphereRetract z g η)`. -/
theorem retraction_first_order_ascent {D : ℕ} (z g : Fin D → ℝ) (hz : normSq z = 1) :
    (∀ η : ℝ,
      HasDerivAt (fun t : ℝ => dot g (sphereRetract z g t))
        (normSq (tangProj z g) * (1 - dot g z * η) /
          (Real.sqrt (1 + η ^ 2 * normSq (tangProj z g))) ^ 3)
        η) ∧
    HasDerivAt (fun t : ℝ => dot g (sphereRetract z g t)) (normSq (tangProj z g)) 0 ∧
    (0 < normSq (tangProj z g) ↔ tangProj z g ≠ 0) ∧
    (∀ η : ℝ, 0 < dot g z → tangProj z g ≠ 0 → 1 / dot g z < η →
      normSq (tangProj z g) * (1 - dot g z * η) /
        (Real.sqrt (1 + η ^ 2 * normSq (tangProj z g))) ^ 3 < 0) ∧
    (∀ η : ℝ, tangProj z g ≠ 0 → 0 < η →
      (dot g z ≤ 0 → dot g z < dot g (sphereRetract z g η)) ∧
      (0 < dot g z →
        (dot g z < dot g (sphereRetract z g η) ↔
          η * ((dot g z) ^ 2 - normSq (tangProj z g)) < 2 * dot g z)) ∧
      (η * dot g z ≤ 2 → dot g z < dot g (sphereRetract z g η))) := by
  set a : ℝ := dot g z
  set s : ℝ := normSq (tangProj z g)
  have hdot_v : dot g (tangProj z g) = s := (tangProj_ascent_nonneg z g hz).1
  have hformula : ∀ t : ℝ,
      dot g (sphereRetract z g t) = (a + t * s) / Real.sqrt (1 + t ^ 2 * s) := by
    intro t
    unfold sphereRetract
    dsimp only
    rw [dot_smul_right, dot_add_right, dot_smul_right, hdot_v,
      (retraction_normSq_ge_one z g t hz).1]
    ring
  have hderiv_all : ∀ η : ℝ,
      HasDerivAt (fun t : ℝ => dot g (sphereRetract z g t))
        (s * (1 - a * η) / (Real.sqrt (1 + η ^ 2 * s)) ^ 3) η := by
    intro η
    have hfun : (fun t : ℝ => dot g (sphereRetract z g t)) =
        fun t : ℝ => (a + t * s) / Real.sqrt (1 + t ^ 2 * s) := funext hformula
    rw [hfun]
    have hrad_pos : 0 < 1 + η ^ 2 * s := by
      have hnn : 0 ≤ η ^ 2 * s := mul_nonneg (sq_nonneg η) (normSq_nonneg _)
      linarith
    have hr_pos : 0 < Real.sqrt (1 + η ^ 2 * s) := Real.sqrt_pos.mpr hrad_pos
    have hnum : HasDerivAt (fun t : ℝ => a + t * s) s η := by
      have h1 := ((hasDerivAt_id η).mul_const s).const_add a
      convert h1 using 1
      ring
    have hrad : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * s) (2 * η * s) η := by
      have h1 := ((hasDerivAt_pow 2 η).mul_const s).const_add (1 : ℝ)
      convert h1 using 1
      ring
    have hden : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 * s))
        ((2 * η * s) / (2 * Real.sqrt (1 + η ^ 2 * s))) η :=
      hrad.sqrt hrad_pos.ne'
    have hq := hnum.div hden hr_pos.ne'
    convert hq using 1
    set r : ℝ := Real.sqrt (1 + η ^ 2 * s)
    have hr_sq : r ^ 2 = 1 + η ^ 2 * s := Real.sq_sqrt hrad_pos.le
    symm
    rw [div_eq_div_iff (pow_ne_zero 2 hr_pos.ne') (pow_ne_zero 3 hr_pos.ne')]
    have h2r : 2 * η * s / (2 * r) = η * s / r := by
      field_simp [hr_pos.ne']
    rw [h2r]
    have hmul : (s * r - (a + η * s) * (η * s / r)) * r ^ 3 =
        (s * r ^ 2 - (a + η * s) * (η * s)) * r ^ 2 := by
      field_simp [hr_pos.ne']
    rw [hmul, hr_sq]
    ring
  have hderiv0 : HasDerivAt (fun t : ℝ => dot g (sphereRetract z g t)) s 0 := by
    have h0 := hderiv_all 0
    convert h0 using 1
    norm_num
  have hpos_iff : 0 < s ↔ tangProj z g ≠ 0 := by
    constructor
    · intro hs h0
      dsimp only [s] at hs
      rw [h0] at hs
      have h0s : normSq (0 : Fin D → ℝ) = 0 := (normSq_eq_zero_iff 0).mpr rfl
      linarith
    · intro hv
      have hnn : 0 ≤ s := normSq_nonneg _
      have hne : s ≠ 0 := fun h0 => hv ((normSq_eq_zero_iff _).mp h0)
      exact lt_of_le_of_ne hnn hne.symm
  have hneg_past : ∀ η : ℝ, 0 < a → tangProj z g ≠ 0 → 1 / a < η →
      s * (1 - a * η) / (Real.sqrt (1 + η ^ 2 * s)) ^ 3 < 0 := by
    intro η ha hv hη
    have hs_pos : 0 < s := hpos_iff.mpr hv
    have haη : 1 < a * η := by
      have h := (div_lt_iff₀ ha).mp hη
      linarith
    have hnum_neg : s * (1 - a * η) < 0 := mul_neg_of_pos_of_neg hs_pos (by linarith)
    have hrad_pos : 0 < 1 + η ^ 2 * s := by
      have hnn : 0 ≤ η ^ 2 * s := mul_nonneg (sq_nonneg η) hs_pos.le
      linarith
    have hden_pos : 0 < (Real.sqrt (1 + η ^ 2 * s)) ^ 3 :=
      pow_pos (Real.sqrt_pos.mpr hrad_pos) 3
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  refine ⟨hderiv_all, hderiv0, hpos_iff, hneg_past, ?_⟩
  intro η hv hη
  have hs_pos : 0 < s := hpos_iff.mpr hv
  have hrad_gt : 1 < 1 + η ^ 2 * s := by nlinarith [sq_pos_of_pos hη]
  have hr_gt : 1 < Real.sqrt (1 + η ^ 2 * s) :=
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + η ^ 2 * s) := Real.sqrt_lt_sqrt zero_le_one hrad_gt
  have hr_pos : 0 < Real.sqrt (1 + η ^ 2 * s) := by linarith
  have hle0 : a ≤ 0 → a < dot g (sphereRetract z g η) := by
    intro ha
    rw [hformula η, lt_div_iff₀ hr_pos]
    nlinarith [mul_pos hη hs_pos]
  have hgt0 : 0 < a →
      (a < dot g (sphereRetract z g η) ↔ η * (a ^ 2 - s) < 2 * a) := by
    intro ha
    rw [hformula η, lt_div_iff₀ hr_pos]
    have hlhs_pos : 0 < a * Real.sqrt (1 + η ^ 2 * s) := mul_pos ha hr_pos
    have hrhs_pos : 0 < a + η * s := by nlinarith [mul_pos hη hs_pos]
    have hsq_eq :
        (a + η * s) ^ 2 - (a * Real.sqrt (1 + η ^ 2 * s)) ^ 2 =
          η * s * (2 * a - η * (a ^ 2 - s)) := by
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + η ^ 2 * s)]
      ring
    have hηs : 0 < η * s := mul_pos hη hs_pos
    constructor
    · intro hlt
      have hsq_lt : (a * Real.sqrt (1 + η ^ 2 * s)) ^ 2 < (a + η * s) ^ 2 := by nlinarith
      have hprod_pos : 0 < η * s * (2 * a - η * (a ^ 2 - s)) := by linarith
      have hfac_pos : 0 < 2 * a - η * (a ^ 2 - s) := by nlinarith
      linarith
    · intro hsharp
      have hprod_pos : 0 < η * s * (2 * a - η * (a ^ 2 - s)) := mul_pos hηs (by linarith)
      have hsq_lt : (a * Real.sqrt (1 + η ^ 2 * s)) ^ 2 < (a + η * s) ^ 2 := by linarith
      nlinarith
  refine ⟨hle0, hgt0, ?_⟩
  intro hstep
  by_cases ha : a ≤ 0
  · exact hle0 ha
  · push Not at ha
    refine (hgt0 ha).mpr ?_
    nlinarith [mul_pos hη hs_pos]

/-- **Theorem 2d-1 — Frozen-Bath Zero Anchor Drift (All-Horizon Multi-Step Invariance).**
Under arbitrary `T`-step iteration `(frozenBathStep update_q)^[T] (anc, q)` of the decoupled
frozen-bath update `(anc, q) ↦ (anc, update_q anc q)`:
1. The anchor configuration `anc` is identically preserved (zero per-anchor squared drift);
2. Both `meanVec` and `nematicCov` of the anchor bath are identically invariant.
*(Structural invariance of the decoupled frozen-bath transition.)* -/
theorem frozen_bath_zero_anchor_drift
    {N D : ℕ}
    (update_q : (Fin N → Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ))
    (anc : Fin N → Fin D → ℝ) (q : Fin D → ℝ) (T : ℕ) :
    ((frozenBathStep update_q)^[T] (anc, q)).1 = anc ∧
    (∀ i : Fin N, normSq (((frozenBathStep update_q)^[T] (anc, q)).1 i - anc i) = 0) ∧
    meanVec ((frozenBathStep update_q)^[T] (anc, q)).1 = meanVec anc ∧
    nematicCov ((frozenBathStep update_q)^[T] (anc, q)).1 = nematicCov anc := by
  have hfst : ∀ n : ℕ, ((frozenBathStep update_q)^[n] (anc, q)).1 = anc := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simpa [frozenBathStep] using ih
  have hT := hfst T
  refine ⟨hT, ?_, by rw [hT], by rw [hT]⟩
  intro i
  rw [hT, sub_self]
  exact (normSq_eq_zero_iff 0).mpr rfl

/-- **Theorem 2d-2 — Frozen-Bath Retracted Online Query Sphere Persistence.**
When the online query evolves by tangential sphere retraction driven by ANY anchor-conditioned
field `field : (Fin N → Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)` and step size `η : ℝ`, a unit
query `normSq q = 1` remains on `S^{D-1}` for EVERY step `T : ℕ` while the anchor bath
remains identically frozen. -/
theorem frozen_bath_retracted_query_persistence
    {N D : ℕ}
    (field : (Fin N → Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ))
    (η : ℝ) (anc : Fin N → Fin D → ℝ) (q : Fin D → ℝ) (hq : normSq q = 1) (T : ℕ) :
    let step := frozenBathStep (fun a x => sphereRetract x (field a x) η)
    (step^[T] (anc, q)).1 = anc ∧ normSq (step^[T] (anc, q)).2 = 1 := by
  intro step
  induction T with
  | zero => exact ⟨rfl, hq⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · simpa [step, frozenBathStep] using ih.1
    · dsimp only [step, frozenBathStep]
      exact retraction_on_sphere _ _ η ih.2

/-- **Theorem 2d-3 — Closed-Form Nyström Linear-Map Frobenius Lipschitz Stability.**
For ANY Nyström projection matrix `P : Matrix (Fin M) (Fin D) ℝ` and ANY two query-anchor
kernel vectors `k₁, k₂ : Fin M → ℝ`,
  `normSq (Pᵀ k₁ - Pᵀ k₂) ≤ frobSq P * normSq (k₁ - k₂)`
and equivalently in Euclidean length,
  `√(normSq (Pᵀ k₁ - Pᵀ k₂)) ≤ √(frobSq P) * √(normSq (k₁ - k₂))`. -/
theorem nystrom_operator_lipschitz
    {M D : ℕ} (P : Matrix (Fin M) (Fin D) ℝ) (k₁ k₂ : Fin M → ℝ) :
    normSq (Matrix.mulVec Pᵀ k₁ - Matrix.mulVec Pᵀ k₂) ≤
      frobSq P * normSq (k₁ - k₂) ∧
    Real.sqrt (normSq (Matrix.mulVec Pᵀ k₁ - Matrix.mulVec Pᵀ k₂)) ≤
      Real.sqrt (frobSq P) * Real.sqrt (normSq (k₁ - k₂)) := by
  have hlin : Matrix.mulVec Pᵀ k₁ - Matrix.mulVec Pᵀ k₂ = Matrix.mulVec Pᵀ (k₁ - k₂) := by
    rw [Matrix.mulVec_sub]
  have hsq : normSq (Matrix.mulVec Pᵀ k₁ - Matrix.mulVec Pᵀ k₂) ≤
      frobSq P * normSq (k₁ - k₂) := by
    rw [hlin, normSq_eq_sum_sq, normSq_eq_sum_sq]
    have hcoord : ∀ j : Fin D,
        (Matrix.mulVec Pᵀ (k₁ - k₂) j) ^ 2 ≤
          (∑ i : Fin M, (P i j) ^ 2) * (∑ i : Fin M, ((k₁ - k₂) i) ^ 2) := by
      intro j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => P i j) (fun i => (k₁ - k₂) i)
    calc
      ∑ j : Fin D, (Matrix.mulVec Pᵀ (k₁ - k₂) j) ^ 2
          ≤ ∑ j : Fin D, ((∑ i : Fin M, (P i j) ^ 2) * (∑ i : Fin M, ((k₁ - k₂) i) ^ 2)) :=
            Finset.sum_le_sum fun j _ => hcoord j
      _ = (∑ j : Fin D, ∑ i : Fin M, (P i j) ^ 2) * (∑ i : Fin M, ((k₁ - k₂) i) ^ 2) :=
            (Finset.sum_mul _ _ _).symm
      _ = frobSq P * (∑ i : Fin M, ((k₁ - k₂) i) ^ 2) := by
            unfold frobSq
            rw [Finset.sum_comm]
  refine ⟨hsq, ?_⟩
  rw [← Real.sqrt_mul (frobSq_nonneg P)]
  exact Real.sqrt_le_sqrt hsq

/-- **Sharpness Witness for `nystrom_operator_lipschitz` (Rank-1 Attainment).**
For EVERY rank-1 matrix `P i j = u i * v j` and `k₁ - k₂ = u`, the Frobenius Lipschitz bound
is attained with exact equality: `normSq (Pᵀ u) = frobSq P * normSq u`. -/
theorem nystrom_lipschitz_rank1_sharp
    {M D : ℕ} (u : Fin M → ℝ) (v : Fin D → ℝ) :
    let P : Matrix (Fin M) (Fin D) ℝ := fun i j => u i * v j
    normSq (Matrix.mulVec Pᵀ u - Matrix.mulVec Pᵀ 0) =
      frobSq P * normSq (u - 0) := by
  intro P
  simp only [Matrix.mulVec_zero, sub_zero]
  rw [normSq_eq_sum_sq, normSq_eq_sum_sq]
  have hcol : ∀ j : Fin D, (Matrix.mulVec Pᵀ u j) ^ 2 =
      (v j) ^ 2 * (∑ i : Fin M, (u i) ^ 2) ^ 2 := by
    intro j
    have hmul : Matrix.mulVec Pᵀ u j = v j * ∑ i : Fin M, (u i) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, P]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, mul_pow]
  simp_rw [hcol, ← Finset.sum_mul]
  have hfrob : frobSq P = (∑ i : Fin M, (u i) ^ 2) * (∑ j : Fin D, (v j) ^ 2) := by
    unfold frobSq
    simp only [P, mul_pow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hfrob]
  ring

end TheoremFamily2

/-! ## 3. Theorem Family 3 — Discrete Gauge-Symmetry Obstruction for Unsupervised Metric Alignment -/

section TheoremFamily3

/-- Zero-distortion Gram/similarity automorphism predicate: `∀ i j, G (σ i) (σ j) = G i j`. -/
def IsGramAutomorphism {α : Type*} (G : α → α → ℝ) (σ : Equiv.Perm α) : Prop :=
  ∀ i j : α, G (σ i) (σ j) = G i j

/-- The automorphism subgroup `gramAut G ≤ Equiv.Perm α` of all permutations preserving `G`. -/
def gramAut {α : Type*} (G : α → α → ℝ) : Subgroup (Equiv.Perm α) where
  carrier := {σ : Equiv.Perm α | IsGramAutomorphism G σ}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ i j := by
    change G (σ (τ i)) (σ (τ j)) = G i j
    rw [hσ (τ i) (τ j), hτ i j]
  inv_mem' {σ} hσ i j := by
    change G (σ.symm i) (σ.symm j) = G i j
    have h := (hσ (σ.symm i) (σ.symm j)).symm
    simpa only [Equiv.apply_symm_apply] using h

/-- Discrete permutation Gromov–Wasserstein (QAP) quadratic distortion of a hard permutation
plan `σ : Equiv.Perm α` on a finite kernel `G : α → α → ℝ`. -/
def gwQuadraticLoss {α : Type*} [Fintype α] (G : α → α → ℝ) (σ : Equiv.Perm α) : ℝ :=
  ∑ i : α, ∑ j : α, (G (σ i) (σ j) - G i j) ^ 2

/-- **Theorem 3a — Gram Automorphism Subgroup & Zero-Loss Gromov–Wasserstein Equivalence.**
For any finite similarity matrix `G : α → α → ℝ`:
1. `gramAut G : Subgroup (Equiv.Perm α)` contains `1` and is closed under `*` and `⁻¹`
   with membership `σ ∈ gramAut G ↔ IsGramAutomorphism G σ`;
2. `0 ≤ gwQuadraticLoss G σ` for every permutation `σ`;
3. `gwQuadraticLoss G σ = 0 ↔ σ ∈ gramAut G`. -/
theorem gramAut_subgroup
    {α : Type*} [Fintype α] (G : α → α → ℝ) :
    (1 : Equiv.Perm α) ∈ gramAut G ∧
    (∀ σ τ : Equiv.Perm α, σ ∈ gramAut G → τ ∈ gramAut G → σ * τ ∈ gramAut G) ∧
    (∀ σ : Equiv.Perm α, σ ∈ gramAut G → σ⁻¹ ∈ gramAut G) ∧
    (∀ σ : Equiv.Perm α,
      (σ ∈ gramAut G ↔ IsGramAutomorphism G σ) ∧
      0 ≤ gwQuadraticLoss G σ ∧
      (gwQuadraticLoss G σ = 0 ↔ σ ∈ gramAut G)) := by
  refine ⟨(gramAut G).one_mem, fun σ τ hσ hτ => (gramAut G).mul_mem hσ hτ,
    fun σ hσ => (gramAut G).inv_mem hσ, fun σ => ?_⟩
  have hmem : σ ∈ gramAut G ↔ IsGramAutomorphism G σ := Iff.rfl
  have hnn : 0 ≤ gwQuadraticLoss G σ := by
    unfold gwQuadraticLoss
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hzero : gwQuadraticLoss G σ = 0 ↔ σ ∈ gramAut G := by
    rw [hmem]
    unfold gwQuadraticLoss IsGramAutomorphism
    constructor
    · intro h i j
      have houter :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg fun b _ => sq_nonneg (G (σ a) (σ b) - G a b))).mp h
          i (Finset.mem_univ i)
      have hinner :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
          sq_nonneg (G (σ i) (σ b) - G i b))).mp houter j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hinner)
    · intro h
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [h i j, sub_self]
      norm_num
  exact ⟨hmem, hnn, hzero⟩

/-- Block domain-symmetric coupling kernel on `Fin K × Fin m`:
`G (c₁, r₁) (c₂, r₂)` depends only on whether `c₁ = c₂` and on the within-domain indices `(r₁, r₂)`. -/
def IsDomainSymmetricKernel {K m : ℕ} (G : (Fin K × Fin m) → (Fin K × Fin m) → ℝ) : Prop :=
  ∃ (G_in G_out : Fin m → Fin m → ℝ),
    ∀ (c₁ c₂ : Fin K) (r₁ r₂ : Fin m),
      G (c₁, r₁) (c₂, r₂) = if c₁ = c₂ then G_in r₁ r₂ else G_out r₁ r₂

/-- Canonical group homomorphism lifting a domain permutation `π : Equiv.Perm (Fin K)` to
`Fin K × Fin m` via `Prod.map π id`. -/
def domainLift {K m : ℕ} : Equiv.Perm (Fin K) →* Equiv.Perm (Fin K × Fin m) where
  toFun π := Equiv.prodCongr π (Equiv.refl (Fin m))
  map_one' := by ext ⟨c, r⟩ <;> rfl
  map_mul' π₁ π₂ := by ext ⟨c, r⟩ <;> rfl

lemma domainLift_apply {K m : ℕ} (π : Equiv.Perm (Fin K)) (p : Fin K × Fin m) :
    domainLift π p = Prod.map π id p := rfl

/-- **Theorem 3b — Block Domain-Swap Gauge-Symmetry Obstruction (`K! ≤ |gramAut G|`).**
For `K` domains with `m` entities per domain (`0 < m`) and ANY domain-symmetric kernel
`G : (Fin K × Fin m) → (Fin K × Fin m) → ℝ`:
1. Every domain permutation `π : Equiv.Perm (Fin K)` lifts via `domainLift π = Prod.map π id`
   into `gramAut G` and achieves exact zero Gromov–Wasserstein quadratic loss;
2. `domainLift` is injective (using `0 < m`);
3. `K! ≤ Fintype.card (gramAut G)` (hence `1 < Fintype.card (gramAut G)` for all `K ≥ 2`,
   and `120 ≤ Fintype.card (gramAut G)` for `K = 5`). -/
theorem block_domain_swap_obstruction
    {K m : ℕ} (hm : 0 < m)
    (G : (Fin K × Fin m) → (Fin K × Fin m) → ℝ)
    (hG : IsDomainSymmetricKernel G)
    [Fintype (gramAut G)] :
    (∀ π : Equiv.Perm (Fin K),
      domainLift (m := m) π ∈ gramAut G ∧
      gwQuadraticLoss G (domainLift (m := m) π) = 0) ∧
    Function.Injective (domainLift (K := K) (m := m)) ∧
    Nat.factorial K ≤ Fintype.card (gramAut G) ∧
    (2 ≤ K → 1 < Fintype.card (gramAut G)) ∧
    (K = 5 → 120 ≤ Fintype.card (gramAut G)) := by
  obtain ⟨G_in, G_out, hker⟩ := hG
  have hmem : ∀ π : Equiv.Perm (Fin K), domainLift (m := m) π ∈ gramAut G := by
    intro π ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
    change G (π c₁, r₁) (π c₂, r₂) = G (c₁, r₁) (c₂, r₂)
    rw [hker (π c₁) (π c₂) r₁ r₂, hker c₁ c₂ r₁ r₂]
    simp [π.injective.eq_iff]
  have hgw : ∀ π : Equiv.Perm (Fin K), gwQuadraticLoss G (domainLift (m := m) π) = 0 :=
    fun π => ((gramAut_subgroup G).2.2.2 (domainLift π)).2.2.mpr (hmem π)
  have hinj : Function.Injective (domainLift (K := K) (m := m)) := by
    intro π₁ π₂ hEq
    apply Equiv.ext
    intro c
    let r₀ : Fin m := ⟨0, hm⟩
    have hpt := congrArg (fun f : Equiv.Perm (Fin K × Fin m) => (f (c, r₀)).1) hEq
    simpa [domainLift] using hpt
  let emb : Equiv.Perm (Fin K) → gramAut G := fun π => ⟨domainLift (m := m) π, hmem π⟩
  have hemb_inj : Function.Injective emb := by
    intro π₁ π₂ hEq
    exact hinj (congrArg Subtype.val hEq)
  have hcard : Nat.factorial K ≤ Fintype.card (gramAut G) := by
    have hle := Fintype.card_le_of_injective emb hemb_inj
    simpa [Fintype.card_perm, Fintype.card_fin] using hle
  refine ⟨fun π => ⟨hmem π, hgw π⟩, hinj, hcard, ?_, ?_⟩
  · intro hK2
    have hfact : 2 ≤ Nat.factorial K := by
      have hmono : Nat.factorial 2 ≤ Nat.factorial K := Nat.factorial_le hK2
      exact le_trans (by decide : 2 ≤ Nat.factorial 2) hmono
    omega
  · intro hK5
    subst hK5
    have h120 : Nat.factorial 5 = 120 := by decide
    omega

/-- **Concrete Euclidean Gram Matrix Witness for Family 3 (with Exact `|gramAut G| = K!` Tightness).**
For ANY `K, m : ℕ`, the Euclidean embedding `x (c, r) := ((r.val + 1 : ℝ)) • e_c` in `ℝ^K`
induces a genuine symmetric Euclidean Gram matrix `G p q := dot (x p) (x q)` that is a
domain-symmetric kernel with `G_in r₁ r₂ = (r₁.val + 1) * (r₂.val + 1) > 0` and `G_out ≡ 0`
(strictly separating within-domain from cross-domain entries). Moreover, whenever `0 < m`,
EVERY `σ ∈ gramAut G` is of the form `domainLift π`, proving the `K!` bound in
`block_domain_swap_obstruction` is **exact**: `Fintype.card (gramAut G) = Nat.factorial K`. -/
theorem domain_symmetric_gram_witness (K m : ℕ) :
    ∃ (x : (Fin K × Fin m) → (Fin K → ℝ)) (G_in G_out : Fin m → Fin m → ℝ),
      let G : (Fin K × Fin m) → (Fin K × Fin m) → ℝ := fun p q => dot (x p) (x q)
      (∀ p q, G p q = G q p) ∧
      (∀ c₁ c₂ r₁ r₂, G (c₁, r₁) (c₂, r₂) = if c₁ = c₂ then G_in r₁ r₂ else G_out r₁ r₂) ∧
      IsDomainSymmetricKernel G ∧
      (∀ r₁ r₂ r₃ r₄, G_out r₁ r₂ ≠ G_in r₃ r₄) ∧
      (0 < m → ∀ [Fintype (gramAut G)], Fintype.card (gramAut G) = Nat.factorial K) := by
  let x : (Fin K × Fin m) → (Fin K → ℝ) := fun p k =>
    if p.1 = k then ((p.2.val : ℝ) + 1) else 0
  let G_in : Fin m → Fin m → ℝ := fun r₁ r₂ => ((r₁.val : ℝ) + 1) * ((r₂.val : ℝ) + 1)
  let G_out : Fin m → Fin m → ℝ := fun _ _ => 0
  let G : (Fin K × Fin m) → (Fin K × Fin m) → ℝ := fun p q => dot (x p) (x q)
  have hker : ∀ c₁ c₂ r₁ r₂, G (c₁, r₁) (c₂, r₂) = if c₁ = c₂ then G_in r₁ r₂ else G_out r₁ r₂ := by
    intro c₁ c₂ r₁ r₂
    dsimp only [G, dot, x, G_in, G_out]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [↓reduceIte]
      have hpt : ∀ k : Fin K,
          (if c₁ = k then ((r₁.val : ℝ) + 1) else 0) *
              (if c₁ = k then ((r₂.val : ℝ) + 1) else 0) =
            if c₁ = k then ((r₁.val : ℝ) + 1) * ((r₂.val : ℝ) + 1) else 0 := by
        intro k; split_ifs <;> ring
      simp_rw [hpt]
      simp
    · simp only [hc, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : c₁ = k
      · subst h1
        simp [Ne.symm hc]
      · simp [h1]
  have hsep : ∀ r₁ r₂ r₃ r₄, G_out r₁ r₂ ≠ G_in r₃ r₄ := by
    intro _ _ r₃ r₄
    dsimp only [G_in, G_out]
    have hpos : 0 < ((r₃.val : ℝ) + 1) * ((r₄.val : ℝ) + 1) := by positivity
    exact ne_of_lt hpos
  refine ⟨x, G_in, G_out, fun p q => dot_comm (x p) (x q), hker, ⟨G_in, G_out, hker⟩, hsep, ?_⟩
  intro hm _
  obtain ⟨hmem, hinj, _, _, _⟩ := block_domain_swap_obstruction hm G ⟨G_in, G_out, hker⟩
  let emb : Equiv.Perm (Fin K) → gramAut G := fun π => ⟨domainLift (m := m) π, (hmem π).1⟩
  have hemb_inj : Function.Injective emb := fun _ _ hEq => hinj (congrArg Subtype.val hEq)
  have hemb_surj : Function.Surjective emb := by
    rintro ⟨σ, hσ⟩
    -- Diagonal entries force `(σ (c, r)).2 = r`.
    have hsnd : ∀ p : Fin K × Fin m, (σ p).2 = p.2 := by
      intro ⟨c, r⟩
      have hdiag : G (σ (c, r)) (σ (c, r)) = G (c, r) (c, r) := hσ (c, r) (c, r)
      have hL := hker (σ (c, r)).1 (σ (c, r)).1 (σ (c, r)).2 (σ (c, r)).2
      rw [Prod.mk.eta] at hL
      have hR := hker c c r r
      rw [hL, hR] at hdiag
      simp only [↓reduceIte, G_in] at hdiag
      have hpos1 : (0 : ℝ) < ((σ (c, r)).2.val : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (r.val : ℝ) + 1 := by positivity
      have hvalR : ((σ (c, r)).2.val : ℝ) = (r.val : ℝ) := by nlinarith
      exact Fin.ext (Nat.cast_injective hvalR)
    -- Separation forces `σ` to preserve same-domain equivalence.
    have hsame : ∀ p q : Fin K × Fin m, (σ p).1 = (σ q).1 ↔ p.1 = q.1 := by
      intro ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
      dsimp only
      have heq : G (σ (c₁, r₁)) (σ (c₂, r₂)) = G (c₁, r₁) (c₂, r₂) := hσ (c₁, r₁) (c₂, r₂)
      have hL := hker (σ (c₁, r₁)).1 (σ (c₂, r₂)).1 (σ (c₁, r₁)).2 (σ (c₂, r₂)).2
      rw [Prod.mk.eta, Prod.mk.eta] at hL
      have hR := hker c₁ c₂ r₁ r₂
      rw [hL, hR] at heq
      constructor
      · intro h1
        by_contra h2
        simp only [h1, h2, ↓reduceIte] at heq
        exact hsep r₁ r₂ (σ (c₁, r₁)).2 (σ (c₂, r₂)).2 heq.symm
      · intro h2
        subst h2
        by_contra h1
        simp only [h1, ↓reduceIte] at heq
        exact hsep (σ (c₁, r₁)).2 (σ (c₁, r₂)).2 r₁ r₂ heq
    let r₀ : Fin m := ⟨0, hm⟩
    let f : Fin K → Fin K := fun c => (σ (c, r₀)).1
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ hEq
      exact (hsame (c₁, r₀) (c₂, r₀)).mp hEq
    let π : Equiv.Perm (Fin K) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨π, Subtype.ext ?_⟩
    apply Equiv.ext
    intro ⟨c, r⟩
    apply Prod.ext
    · change f c = (σ (c, r)).1
      exact ((hsame (c, r₀) (c, r)).mpr rfl)
    · change r = (σ (c, r)).2
      exact (hsnd (c, r)).symm
  have hcard : Fintype.card (Equiv.Perm (Fin K)) = Fintype.card (gramAut G) :=
    Fintype.card_of_bijective ⟨hemb_inj, hemb_surj⟩
  rw [← hcard, Fintype.card_perm, Fintype.card_fin]

/-- **Theorem 3c — Sharp Anchor Symmetry-Breaking Threshold for `S_K` Domain Swaps.**
1. Fixing one anchor `(c, r c)` in EVERY domain `c : Fin K` forces `π = 1`;
2. Even fixing one anchor in `K - 1` domains (every `c ≠ c₀`) forces `π = 1`;
3. Sharpness (`K - 2` anchors insufficient): for ANY two distinct unanchored domains
   `c₁ ≠ c₂` and ANY domain-symmetric kernel `G` with `0 < m`, `π := Equiv.swap c₁ c₂` is
   nontrivial (`π ≠ 1` and `domainLift π ≠ 1`), lies in `gramAut G`, and fixes every entity
   in all remaining `K - 2` domains. -/
theorem one_anchor_per_domain_breaks_swap_symmetry
    {K m : ℕ} :
    (∀ (r : Fin K → Fin m) (π : Equiv.Perm (Fin K)),
      (∀ c : Fin K, domainLift (m := m) π (c, r c) = (c, r c)) → π = 1) ∧
    (∀ (c₀ : Fin K) (r : Fin K → Fin m) (π : Equiv.Perm (Fin K)),
      (∀ c : Fin K, c ≠ c₀ → domainLift (m := m) π (c, r c) = (c, r c)) → π = 1) ∧
    (∀ (_hm : 0 < m) (G : (Fin K × Fin m) → (Fin K × Fin m) → ℝ)
      (_hG : IsDomainSymmetricKernel G) (c₁ c₂ : Fin K),
      c₁ ≠ c₂ →
      let π := Equiv.swap c₁ c₂
      π ≠ 1 ∧
      domainLift (m := m) π ≠ 1 ∧
      domainLift (m := m) π ∈ gramAut G ∧
      (∀ (c : Fin K) (s : Fin m), c ≠ c₁ → c ≠ c₂ → domainLift (m := m) π (c, s) = (c, s))) := by
  have hk_minus_one :
      ∀ (c₀ : Fin K) (r : Fin K → Fin m) (π : Equiv.Perm (Fin K)),
        (∀ c : Fin K, c ≠ c₀ → domainLift (m := m) π (c, r c) = (c, r c)) → π = 1 := by
    intro c₀ r π hfix
    have hother : ∀ c : Fin K, c ≠ c₀ → π c = c := by
      intro c hc
      have h := congrArg Prod.fst (hfix c hc)
      simpa [domainLift] using h
    apply Equiv.ext
    intro c
    by_cases hc : c = c₀
    · subst hc
      change π c = c
      by_contra hne
      have hfix_img : π (π c) = π c := hother (π c) hne
      exact hne (π.injective hfix_img)
    · exact hother c hc
  refine ⟨?_, hk_minus_one, ?_⟩
  · intro r π hfix
    apply Equiv.ext
    intro c
    have h := congrArg Prod.fst (hfix c)
    simpa [domainLift] using h
  · intro hm G hG c₁ c₂ hne
    dsimp only
    letI : Fintype (gramAut G) := Fintype.ofFinite _
    have hswap_ne : Equiv.swap c₁ c₂ ≠ 1 := by
      intro h1
      have h := congrArg (fun f : Equiv.Perm (Fin K) => f c₁) h1
      simp at h
      exact hne h.symm
    obtain ⟨hmem_all, hinj, _, _, _⟩ := block_domain_swap_obstruction hm G hG
    have hlift_ne : domainLift (m := m) (Equiv.swap c₁ c₂) ≠ 1 := by
      intro h1
      have h1' : domainLift (m := m) (Equiv.swap c₁ c₂) = domainLift (m := m) 1 := by
        simpa [map_one] using h1
      exact hswap_ne (hinj h1')
    refine ⟨hswap_ne, hlift_ne, (hmem_all (Equiv.swap c₁ c₂)).1, ?_⟩
    intro c s hc1 hc2
    change (Equiv.swap c₁ c₂ c, s) = (c, s)
    rw [Equiv.swap_apply_of_ne_of_ne hc1 hc2]

/-- **Theorem 3d — Arbitrary Automorphism Zero Cross-Domain Leakage Under Separated Kernels.**
Not restricted to `domainLift`: if `G (c₁, r₁) (c₂, r₂) = if c₁ = c₂ then G_in r₁ r₂ else G_out r₁ r₂`
separates within-domain and cross-domain values (`∀ r₁ r₂ r₃ r₄, G_out r₁ r₂ ≠ G_in r₃ r₄`),
and ANY zero-loss Gram automorphism `σ ∈ gramAut G` fixes one anchor `(c, r c)` in all domains
except possibly one `c₀` (in particular, one anchor in every domain), then EVERY entity `(c, s)`
is mapped strictly inside its own domain: `(σ (c, s)).1 = c`. -/
theorem domain_separated_anchors_prevent_cross_domain_leakage
    {K m : ℕ}
    (G : (Fin K × Fin m) → (Fin K × Fin m) → ℝ)
    (G_in G_out : Fin m → Fin m → ℝ)
    (hker : ∀ (c₁ c₂ : Fin K) (r₁ r₂ : Fin m),
      G (c₁, r₁) (c₂, r₂) = if c₁ = c₂ then G_in r₁ r₂ else G_out r₁ r₂)
    (hsep : ∀ r₁ r₂ r₃ r₄ : Fin m, G_out r₁ r₂ ≠ G_in r₃ r₄)
    (c₀ : Fin K) (r : Fin K → Fin m)
    (σ : Equiv.Perm (Fin K × Fin m)) (hσ : σ ∈ gramAut G)
    (hfix : ∀ c : Fin K, c ≠ c₀ → σ (c, r c) = (c, r c)) :
    ∀ (c : Fin K) (s : Fin m), (σ (c, s)).1 = c := by
  -- Step 1: `σ` preserves same-domain equivalence for ALL pairs.
  have hsame : ∀ p q : Fin K × Fin m, (σ p).1 = (σ q).1 ↔ p.1 = q.1 := by
    intro ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
    dsimp only
    have heq : G (σ (c₁, r₁)) (σ (c₂, r₂)) = G (c₁, r₁) (c₂, r₂) := hσ (c₁, r₁) (c₂, r₂)
    have hL := hker (σ (c₁, r₁)).1 (σ (c₂, r₂)).1 (σ (c₁, r₁)).2 (σ (c₂, r₂)).2
    have hR := hker c₁ c₂ r₁ r₂
    rw [Prod.mk.eta, Prod.mk.eta] at hL
    rw [hL, hR] at heq
    constructor
    · intro h1
      by_contra h2
      simp only [h1, h2, ↓reduceIte] at heq
      exact hsep r₁ r₂ (σ (c₁, r₁)).2 (σ (c₂, r₂)).2 heq.symm
    · intro h2
      subst h2
      by_contra h1
      simp only [h1, ↓reduceIte] at heq
      exact hsep (σ (c₁, r₁)).2 (σ (c₁, r₂)).2 r₁ r₂ heq
  -- Step 2: deduce `(σ (c, s)).1 = c` for `c ≠ c₀`, then for `c = c₀` by disjointness.
  intro c s
  by_cases hc : c = c₀
  · subst hc
    by_contra hne
    set c' : Fin K := (σ (c, s)).1
    have hc'_ne : c' ≠ c := hne
    have hsame_anchor : (σ (c, s)).1 = (σ (c', r c')).1 := by
      rw [hfix c' hc'_ne]
    have hdom_eq : c = c' := (hsame (c, s) (c', r c')).mp hsame_anchor
    exact hc'_ne hdom_eq.symm
  · have hpair := (hsame (c, s) (c, r c)).mpr rfl
    rw [hfix c hc] at hpair
    exact hpair

end TheoremFamily3

/-! ## 4. Theorem Family 4 — Cross-Modal Orthogonal Alignment Composition & Triangle Transfer Bound -/

section TheoremFamily4

/-- Orthogonal projector predicate on `D × D` real matrices: symmetric and idempotent. -/
def IsOrthoProjector {D : ℕ} (P : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P

/-- **Theorem 4a — Orthogonal Group Characterization & Frobenius Norm Invariance.**
For any `N, D : ℕ`, `X : Matrix (Fin N) (Fin D) ℝ`, and `R : Matrix (Fin D) (Fin D) ℝ`:
1. `R ∈ Matrix.orthogonalGroup (Fin D) ℝ` iff `Rᵀ * R = 1`, iff `R * Rᵀ = 1`, iff
   `∀ a b, ∑ k, R k a * R k b = if a = b then 1 else 0` (full `O(D)`, reflections included);
2. Whenever `R ∈ Matrix.orthogonalGroup (Fin D) ℝ`, right-multiplying by `R` or `Rᵀ` preserves
   squared Frobenius norm identically: `frobSq (X * R) = frobSq X` and `frobSq (X * Rᵀ) = frobSq X`. -/
theorem ortho_preserves_frobSq
    {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) (R : Matrix (Fin D) (Fin D) ℝ) :
    ((R ∈ Matrix.orthogonalGroup (Fin D) ℝ ↔ Rᵀ * R = 1) ∧
     (R ∈ Matrix.orthogonalGroup (Fin D) ℝ ↔ R * Rᵀ = 1) ∧
     (R ∈ Matrix.orthogonalGroup (Fin D) ℝ ↔
       ∀ a b : Fin D, ∑ k : Fin D, R k a * R k b = if a = b then 1 else 0)) ∧
    (R ∈ Matrix.orthogonalGroup (Fin D) ℝ →
      frobSq (X * R) = frobSq X ∧ frobSq (X * Rᵀ) = frobSq X) := by
  have h1 : R ∈ Matrix.orthogonalGroup (Fin D) ℝ ↔ Rᵀ * R = 1 :=
    Matrix.mem_orthogonalGroup_iff' (Fin D) ℝ
  have h2 : R ∈ Matrix.orthogonalGroup (Fin D) ℝ ↔ R * Rᵀ = 1 :=
    Matrix.mem_orthogonalGroup_iff (Fin D) ℝ
  have h3 : R ∈ Matrix.orthogonalGroup (Fin D) ℝ ↔
      ∀ a b : Fin D, ∑ k : Fin D, R k a * R k b = if a = b then 1 else 0 := by
    rw [h1]
    constructor
    · intro h a b
      have hab := congrArg (fun M : Matrix (Fin D) (Fin D) ℝ => M a b) h
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hab
    · intro h
      ext a b
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h a b
  refine ⟨⟨h1, h2, h3⟩, ?_⟩
  intro hR
  have hRRt : R * Rᵀ = 1 := h2.mp hR
  have hRtR : Rᵀ * R = 1 := h1.mp hR
  constructor
  · rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose]
    have hmul : (X * R) * (X * R)ᵀ = X * (R * Rᵀ) * Xᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmul, hRRt, Matrix.mul_one]
  · rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose]
    have hmul : (X * Rᵀ) * (X * Rᵀ)ᵀ = X * (Rᵀ * R) * Xᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmul, hRtR, Matrix.mul_one]

/-- **General Matrix Frobenius Triangle & Quadratic Bounds.**
For ANY `m, n : ℕ` and ANY matrices `A, B, C : Matrix (Fin m) (Fin n) ℝ`:
1. `√(frobSq (A + B)) ≤ √(frobSq A) + √(frobSq B)`;
2. `√(frobSq (A - B)) ≤ √(frobSq (A - C)) + √(frobSq (B - C))`;
3. `frobSq (A - B) ≤ 2 * frobSq (A - C) + 2 * frobSq (B - C)`. -/
theorem frob_triangle_bound
    {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (A + B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) ∧
    Real.sqrt (frobSq (A - B)) ≤ Real.sqrt (frobSq (A - C)) + Real.sqrt (frobSq (B - C)) ∧
    frobSq (A - B) ≤ 2 * frobSq (A - C) + 2 * frobSq (B - C) := by
  have hadd : ∀ P Q : Matrix (Fin m) (Fin n) ℝ,
      Real.sqrt (frobSq (P + Q)) ≤ Real.sqrt (frobSq P) + Real.sqrt (frobSq Q) := by
    intro P Q
    have hcs : (frobInner P Q) ^ 2 ≤ frobSq P * frobSq Q :=
      frobInner_sq_le_frobSq_mul_frobSq P Q
    have hinner : frobInner P Q ≤ Real.sqrt (frobSq P) * Real.sqrt (frobSq Q) := by
      rw [← Real.sqrt_mul (frobSq_nonneg P)]
      exact Real.le_sqrt_of_sq_le hcs
    have hsq : frobSq (P + Q) ≤ (Real.sqrt (frobSq P) + Real.sqrt (frobSq Q)) ^ 2 := by
      rw [frobSq_add, add_sq, Real.sq_sqrt (frobSq_nonneg P), Real.sq_sqrt (frobSq_nonneg Q)]
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt (frobSq P) + Real.sqrt (frobSq Q) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc
      Real.sqrt (frobSq (P + Q))
          ≤ Real.sqrt ((Real.sqrt (frobSq P) + Real.sqrt (frobSq Q)) ^ 2) :=
            Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (frobSq P) + Real.sqrt (frobSq Q) := Real.sqrt_sq hrhs_nn
  have htri : Real.sqrt (frobSq (A - B)) ≤
      Real.sqrt (frobSq (A - C)) + Real.sqrt (frobSq (B - C)) := by
    have hdecomp : A - B = (A - C) + (C - B) := by abel
    rw [hdecomp]
    have h := hadd (A - C) (C - B)
    rwa [frobSq_sub_comm C B] at h
  have hquad : frobSq (A - B) ≤ 2 * frobSq (A - C) + 2 * frobSq (B - C) := by
    have hsq : frobSq (A - B) ≤
        (Real.sqrt (frobSq (A - C)) + Real.sqrt (frobSq (B - C))) ^ 2 := by
      rw [← Real.sq_sqrt (frobSq_nonneg (A - B))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
    have hamgm :
        (Real.sqrt (frobSq (A - C)) + Real.sqrt (frobSq (B - C))) ^ 2 ≤
          2 * frobSq (A - C) + 2 * frobSq (B - C) := by
      have hdiff : 0 ≤ (Real.sqrt (frobSq (A - C)) - Real.sqrt (frobSq (B - C))) ^ 2 :=
        sq_nonneg _
      have hsq1 : (Real.sqrt (frobSq (A - C))) ^ 2 = frobSq (A - C) :=
        Real.sq_sqrt (frobSq_nonneg _)
      have hsq2 : (Real.sqrt (frobSq (B - C))) ^ 2 = frobSq (B - C) :=
        Real.sq_sqrt (frobSq_nonneg _)
      nlinarith
    exact le_trans hsq hamgm
  exact ⟨hadd A B, htri, hquad⟩

/-- **Theorem 4b — Cross-Modal Orthogonal Alignment Composition & Triangle Transfer Bound.**
Given two modality embedding matrices `X_A, X_B : Matrix (Fin N) (Fin D) ℝ` aligned to a shared
frame `U : Matrix (Fin N) (Fin D) ℝ` via orthogonal maps `R_A, R_B ∈ Matrix.orthogonalGroup (Fin D) ℝ`
(full `O(D)`, reflections included), the composed cross-modal map `R_AB := R_A * R_Bᵀ` satisfies:
1. `R_AB ∈ Matrix.orthogonalGroup (Fin D) ℝ`;
2. `√(frobSq (X_A * R_AB - X_B)) ≤ √(frobSq (X_A * R_A - U)) + √(frobSq (X_B * R_B - U))`;
3. `frobSq (X_A * R_AB - X_B) ≤ 2 * frobSq (X_A * R_A - U) + 2 * frobSq (X_B * R_B - U)`;
4. Exact recovery when both modalities align identically: `X_A * R_A = U → X_B * R_B = U → X_A * R_AB = X_B`. -/
theorem cross_modal_procrustes_transfer_bound
    {N D : ℕ}
    (X_A X_B U : Matrix (Fin N) (Fin D) ℝ)
    (R_A R_B : Matrix (Fin D) (Fin D) ℝ)
    (hRA : R_A ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hRB : R_B ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    let R_AB : Matrix (Fin D) (Fin D) ℝ := R_A * R_Bᵀ
    R_AB ∈ Matrix.orthogonalGroup (Fin D) ℝ ∧
    Real.sqrt (frobSq (X_A * R_AB - X_B)) ≤
      Real.sqrt (frobSq (X_A * R_A - U)) + Real.sqrt (frobSq (X_B * R_B - U)) ∧
    frobSq (X_A * R_AB - X_B) ≤
      2 * frobSq (X_A * R_A - U) + 2 * frobSq (X_B * R_B - U) ∧
    (X_A * R_A = U → X_B * R_B = U → X_A * R_AB = X_B) := by
  intro R_AB
  have hRA_mul : R_A * R_Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp hRA
  have hRB_tmul : R_Bᵀ * R_B = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin D) ℝ).mp hRB
  have hRAB : R_AB ∈ Matrix.orthogonalGroup (Fin D) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    dsimp only [R_AB]
    calc
      (R_A * R_Bᵀ) * (R_A * R_Bᵀ)ᵀ
          = R_A * (R_Bᵀ * R_B) * R_Aᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = R_A * (1 : Matrix (Fin D) (Fin D) ℝ) * R_Aᵀ := by rw [hRB_tmul]
      _ = R_A * R_Aᵀ := by rw [Matrix.mul_one]
      _ = 1 := hRA_mul
  have hfrob_eq : frobSq (X_A * R_AB - X_B) = frobSq (X_A * R_A - X_B * R_B) := by
    have hinv := ((ortho_preserves_frobSq (X_A * R_AB - X_B) R_B).2 hRB).1
    have hmul : (X_A * R_AB - X_B) * R_B = X_A * R_A - X_B * R_B := by
      dsimp only [R_AB]
      rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hRB_tmul, Matrix.mul_one]
    rw [← hinv, hmul]
  obtain ⟨_, htri, hquad⟩ := frob_triangle_bound (X_A * R_A) (X_B * R_B) U
  refine ⟨hRAB, ?_, ?_, ?_⟩
  · rw [hfrob_eq]; exact htri
  · rw [hfrob_eq]; exact hquad
  · intro hA hB
    have h0 : frobSq (X_A * R_AB - X_B) = 0 := by
      rw [hfrob_eq, hA, hB, sub_self]
      exact (frobSq_eq_zero_iff (0 : Matrix (Fin N) (Fin D) ℝ)).mpr rfl
    exact sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp h0)

/-- **Theorem 4c — Orthogonal Subspace Projector Grassmann Chordal Distance, Equality Iff & Triangle Bound.**
For ANY orthonormal-column frames `Q_A, Q_B, Q_star : Matrix (Fin D) (Fin r) ℝ`
(`Q_Aᵀ Q_A = Q_Bᵀ Q_B = Q_starᵀ Q_star = 1`; non-vacuous iff `r ≤ D`, see
`orthoProjector_nonvacuity_witness`), letting `P_X := Q_X * Q_Xᵀ`:
1. `P_A`, `P_B`, `P_star` are genuine orthogonal projectors (`Pᵀ = P ∧ P * P = P`) with `frobSq P_A = r`;
2. `P_A` is right-`O(r)` basis-gauge invariant: `(Q_A * R) * (Q_A * R)ᵀ = P_A` for all `R ∈ O(r)`;
3. Exact Grassmann chordal-distance identity & equality characterization:
   `frobSq (P_A - P_B) = 2 * ((r : ℝ) - frobSq (Q_Aᵀ * Q_B))`, `frobSq (Q_Aᵀ * Q_B) ≤ r`, AND
     `P_A = P_B ↔ frobSq (Q_Aᵀ * Q_B) = (r : ℝ)` and
     `P_A = P_B ↔ ∃ R : Matrix (Fin r) (Fin r) ℝ, R ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧ Q_B = Q_A * R`;
4. Subspace-projector Frobenius triangle transfer bound:
   `√(frobSq (P_A - P_B)) ≤ √(frobSq (P_A - P_star)) + √(frobSq (P_B - P_star))`. -/
theorem orthoProjector_grassmann_transfer_bound
    {D r : ℕ}
    (Q_A Q_B Q_star : Matrix (Fin D) (Fin r) ℝ)
    (hA : Q_Aᵀ * Q_A = 1)
    (hB : Q_Bᵀ * Q_B = 1)
    (hS : Q_starᵀ * Q_star = 1) :
    let P_A : Matrix (Fin D) (Fin D) ℝ := Q_A * Q_Aᵀ
    let P_B : Matrix (Fin D) (Fin D) ℝ := Q_B * Q_Bᵀ
    let P_star : Matrix (Fin D) (Fin D) ℝ := Q_star * Q_starᵀ
    (IsOrthoProjector P_A ∧ IsOrthoProjector P_B ∧ IsOrthoProjector P_star) ∧
    frobSq P_A = (r : ℝ) ∧
    (∀ R : Matrix (Fin r) (Fin r) ℝ, R ∈ Matrix.orthogonalGroup (Fin r) ℝ →
      (Q_A * R) * (Q_A * R)ᵀ = P_A) ∧
    (frobSq (P_A - P_B) = 2 * ((r : ℝ) - frobSq (Q_Aᵀ * Q_B)) ∧
      frobSq (Q_Aᵀ * Q_B) ≤ (r : ℝ) ∧
      (P_A = P_B ↔ frobSq (Q_Aᵀ * Q_B) = (r : ℝ)) ∧
      (P_A = P_B ↔ ∃ R : Matrix (Fin r) (Fin r) ℝ,
        R ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧ Q_B = Q_A * R)) ∧
    Real.sqrt (frobSq (P_A - P_B)) ≤
      Real.sqrt (frobSq (P_A - P_star)) + Real.sqrt (frobSq (P_B - P_star)) := by
  intro P_A P_B P_star
  have hproj : ∀ (Q : Matrix (Fin D) (Fin r) ℝ), Qᵀ * Q = 1 →
      IsOrthoProjector (Q * Qᵀ) ∧ frobSq (Q * Qᵀ) = (r : ℝ) := by
    intro Q hQ
    have hsym : (Q * Qᵀ)ᵀ = Q * Qᵀ := by simp [Matrix.transpose_mul]
    have hidem : (Q * Qᵀ) * (Q * Qᵀ) = Q * Qᵀ := by
      calc
        (Q * Qᵀ) * (Q * Qᵀ) = Q * (Qᵀ * Q) * Qᵀ := by simp [Matrix.mul_assoc]
        _ = Q * (1 : Matrix (Fin r) (Fin r) ℝ) * Qᵀ := by rw [hQ]
        _ = Q * Qᵀ := by rw [Matrix.mul_one]
    have hfrob : frobSq (Q * Qᵀ) = (r : ℝ) := by
      rw [frobSq_eq_trace_transpose_mul, hsym, hidem, Matrix.trace_mul_comm, hQ]
      simp [Matrix.trace]
    exact ⟨⟨hsym, hidem⟩, hfrob⟩
  obtain ⟨hPA, hfrobA⟩ := hproj Q_A hA
  obtain ⟨hPB, hfrobB⟩ := hproj Q_B hB
  obtain ⟨hPS, _⟩ := hproj Q_star hS
  have hgauge : ∀ R : Matrix (Fin r) (Fin r) ℝ, R ∈ Matrix.orthogonalGroup (Fin r) ℝ →
      (Q_A * R) * (Q_A * R)ᵀ = P_A := by
    intro R hR
    have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hR
    dsimp only [P_A]
    calc
      (Q_A * R) * (Q_A * R)ᵀ = Q_A * (R * Rᵀ) * Q_Aᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q_A * (1 : Matrix (Fin r) (Fin r) ℝ) * Q_Aᵀ := by rw [hRRt]
      _ = Q_A * Q_Aᵀ := by rw [Matrix.mul_one]
  have hchord : frobSq (P_A - P_B) = 2 * ((r : ℝ) - frobSq (Q_Aᵀ * Q_B)) := by
    have htr_sub : frobSq (P_A - P_B) =
        Matrix.trace (P_A * P_A) + Matrix.trace (P_B * P_B) -
          Matrix.trace (P_A * P_B) - Matrix.trace (P_B * P_A) := by
      rw [frobSq_eq_trace_transpose_mul]
      have hsym : (P_A - P_B)ᵀ = P_A - P_B := by
        rw [Matrix.transpose_sub, hPA.1, hPB.1]
      rw [hsym, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      ring
    have htrA : Matrix.trace (P_A * P_A) = (r : ℝ) := by
      rw [← hfrobA, frobSq_eq_trace_transpose_mul, hPA.1]
    have htrB : Matrix.trace (P_B * P_B) = (r : ℝ) := by
      rw [← hfrobB, frobSq_eq_trace_transpose_mul, hPB.1]
    have htrAB : Matrix.trace (P_A * P_B) = frobSq (Q_Aᵀ * Q_B) := by
      rw [frobSq_eq_trace_mul_transpose]
      dsimp only [P_A, P_B]
      calc
        Matrix.trace ((Q_A * Q_Aᵀ) * (Q_B * Q_Bᵀ))
            = Matrix.trace (Q_A * (Q_Aᵀ * Q_B * Q_Bᵀ)) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace ((Q_Aᵀ * Q_B * Q_Bᵀ) * Q_A) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Q_Aᵀ * Q_B) * (Q_Aᵀ * Q_B)ᵀ) := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have htrBA : Matrix.trace (P_B * P_A) = frobSq (Q_Aᵀ * Q_B) := by
      rw [Matrix.trace_mul_comm, htrAB]
    rw [htr_sub, htrA, htrB, htrAB, htrBA]
    ring
  have hle_r : frobSq (Q_Aᵀ * Q_B) ≤ (r : ℝ) := by
    have hnn := frobSq_nonneg (P_A - P_B)
    linarith
  have heq_frob : P_A = P_B ↔ frobSq (Q_Aᵀ * Q_B) = (r : ℝ) := by
    constructor
    · intro heq
      have h0 : frobSq (P_A - P_B) = 0 := by
        rw [heq, sub_self]; exact (frobSq_eq_zero_iff 0).mpr rfl
      linarith
    · intro hf
      have h0 : frobSq (P_A - P_B) = 0 := by linarith
      exact sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp h0)
  have heq_ortho : P_A = P_B ↔
      ∃ R : Matrix (Fin r) (Fin r) ℝ,
        R ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧ Q_B = Q_A * R := by
    constructor
    · intro hP
      refine ⟨Q_Aᵀ * Q_B, ?_, ?_⟩
      · rw [Matrix.mem_orthogonalGroup_iff']
        calc
          (Q_Aᵀ * Q_B)ᵀ * (Q_Aᵀ * Q_B)
              = Q_Bᵀ * (Q_A * Q_Aᵀ) * Q_B := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Q_Bᵀ * (Q_B * Q_Bᵀ) * Q_B := by rw [show Q_A * Q_Aᵀ = Q_B * Q_Bᵀ from hP]
          _ = (Q_Bᵀ * Q_B) * (Q_Bᵀ * Q_B) := by simp [Matrix.mul_assoc]
          _ = (1 : Matrix (Fin r) (Fin r) ℝ) * 1 := by rw [hB]
          _ = 1 := by rw [Matrix.mul_one]
      · calc
          Q_B = Q_B * (1 : Matrix (Fin r) (Fin r) ℝ) := (Matrix.mul_one Q_B).symm
          _ = Q_B * (Q_Bᵀ * Q_B) := by rw [hB]
          _ = (Q_B * Q_Bᵀ) * Q_B := by simp [Matrix.mul_assoc]
          _ = (Q_A * Q_Aᵀ) * Q_B := by rw [show Q_A * Q_Aᵀ = Q_B * Q_Bᵀ from hP]
          _ = Q_A * (Q_Aᵀ * Q_B) := by simp [Matrix.mul_assoc]
    · rintro ⟨R, hR, hQ⟩
      dsimp only [P_B]
      rw [hQ, hgauge R hR]
  exact ⟨⟨hPA, hPB, hPS⟩, hfrobA, hgauge, ⟨hchord, hle_r, heq_frob, heq_ortho⟩,
    (frob_triangle_bound P_A P_B P_star).2.1⟩

/-- **Exact Existence Iff & Nontrivial Witness for `orthoProjector_grassmann_transfer_bound`.**
1. An orthonormal-column frame `Q : Matrix (Fin D) (Fin r) ℝ` (`Qᵀ * Q = 1`) exists IF AND ONLY IF
   `r ≤ D` (so `orthoProjector_grassmann_transfer_bound` is non-vacuous iff `r ≤ D`);
2. Concrete nontrivial pair at `D = 2, r = 1`: orthogonal coordinate lines `Q_A, Q_B` satisfy
   `Q_Aᵀ Q_A = 1`, `Q_Bᵀ Q_B = 1`, `P_A ≠ P_B`, `frobSq (Q_Aᵀ Q_B) = 0`, and
   `frobSq (P_A - P_B) = 2`. -/
theorem orthoProjector_nonvacuity_witness (D r : ℕ) :
    ((∃ Q : Matrix (Fin D) (Fin r) ℝ, Qᵀ * Q = 1) ↔ r ≤ D) ∧
    (∃ Q_A Q_B : Matrix (Fin 2) (Fin 1) ℝ,
      Q_Aᵀ * Q_A = 1 ∧ Q_Bᵀ * Q_B = 1 ∧
      Q_A * Q_Aᵀ ≠ Q_B * Q_Bᵀ ∧
      frobSq (Q_Aᵀ * Q_B) = 0 ∧
      frobSq (Q_A * Q_Aᵀ - Q_B * Q_Bᵀ) = 2) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨Q, hQ⟩
      have hinj : Function.Injective (Matrix.mulVecLin Q) := by
        intro u v huv
        have h1 : (Qᵀ * Q).mulVec u = (Qᵀ * Q).mulVec v := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          exact congrArg Qᵀ.mulVec huv
        simpa [hQ] using h1
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simpa [Module.finrank_fin_fun] using hle
    · intro hr
      let Q : Matrix (Fin D) (Fin r) ℝ := fun i j => if i.val = j.val then 1 else 0
      refine ⟨Q, ?_⟩
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q]
      have hpt : ∀ k : Fin D,
          (if k.val = a.val then (1 : ℝ) else 0) * (if k.val = b.val then (1 : ℝ) else 0) =
            if k = ⟨a.val, lt_of_lt_of_le a.isLt hr⟩ then (if a = b then (1 : ℝ) else 0) else 0 := by
        intro k
        by_cases hk : k = ⟨a.val, lt_of_lt_of_le a.isLt hr⟩
        · subst hk
          by_cases hab : a = b
          · subst hab; simp
          · have hval : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
            simp [hab, hval]
        · have hval : k.val ≠ a.val := fun hv => hk (Fin.ext hv)
          simp [hk, hval]
      simp_rw [hpt]
      simp
  · let Q_A : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 1 else 0
    let Q_B : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 1 then 1 else 0
    have hQA : Q_Aᵀ * Q_A = 1 := by
      ext a b
      fin_cases a; fin_cases b
      simp [Matrix.mul_apply, Q_A]
    have hQB : Q_Bᵀ * Q_B = 1 := by
      ext a b
      fin_cases a; fin_cases b
      simp [Matrix.mul_apply, Q_B]
    have hne : Q_A * Q_Aᵀ ≠ Q_B * Q_Bᵀ := by
      intro heq
      have h00 := congrFun (congrFun heq 0) 0
      simp [Matrix.mul_apply, Q_A, Q_B] at h00
    have hcross : frobSq (Q_Aᵀ * Q_B) = 0 := by
      simp [frobSq, Matrix.mul_apply, Q_A, Q_B]
    have hfrob : frobSq (Q_A * Q_Aᵀ - Q_B * Q_Bᵀ) = 2 := by
      simp [frobSq, Matrix.mul_apply, Fin.sum_univ_two, Q_A, Q_B]
      norm_num
    exact ⟨Q_A, Q_B, hQA, hQB, hne, hcross, hfrob⟩

end TheoremFamily4

/-! ## Registered Foundation Nodes (1-to-1 with All 26 Headline Theorems & Witnesses) -/

section RegisteredNodes

def node_infonce_second_order_eq_mean_plus_nematic : NodeMeta :=
  { decl := ``infonce_second_order_eq_mean_plus_nematic,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 1A (SECOND-ORDER PAIRWISE KERNEL MOMENT EXPANSION): exact algebraic identity equating double-averaged quadratic Taylor kernel to 1 + β‖meanVec z‖² + (β²/2)‖nematicCov z‖_F² (uncentered second moment)",
    paper := "Zero-NN Frontier Formalization (Theorem Family 1a)" }

def node_frobSq_traceless_pythagorean : NodeMeta :=
  { decl := ``frobSq_traceless_pythagorean,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 1B-0 (TRACELESS NEMATIC Q-TENSOR PYTHAGOREAN IDENTITY): for all D : ℕ, ‖M‖_F² = (tr M)²/D + ‖M - (tr M / D) I‖_F²",
    paper := "Zero-NN Frontier Formalization (Theorem Family 1b)" }

def node_nematic_cov_frobSq_lower_bound : NodeMeta :=
  { decl := ``nematic_cov_frobSq_lower_bound,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 1B-1 (SECOND-MOMENT TRACE IDENTITY & CAUCHY-SCHWARZ BOUND): unconditionally tr(nematicCov z) = (∑ ‖z_i‖²)/N and (tr(nematicCov z))² ≤ D · ‖nematicCov z‖_F²",
    paper := "Zero-NN Frontier Formalization (Theorem Family 1b)" }

def node_unit_sphere_nematic_isotropy_bound : NodeMeta :=
  { decl := ``unit_sphere_nematic_isotropy_bound,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 1B-2 (UNIT-SPHERE NEMATIC ISOTROPY BOUND & EQUILIBRIUM IFF): on S^{D-1} (N > 0), derives D > 0 and proves 1/D ≤ ‖nematicCov z‖_F² with equality iff nematicCov z = (1/D) I",
    paper := "Zero-NN Frontier Formalization (Theorem Family 1b)" }

def node_isotropic_nematicCov_requires_card_ge_dim : NodeMeta :=
  { decl := ``isotropic_nematicCov_requires_card_ge_dim,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 1B-3 (RANK LOWER BOUND FOR ISOTROPIC SECOND-MOMENT EQUILIBRIUM): nematicCov z = (1/D) I forces D ≤ N",
    paper := "Zero-NN Frontier Formalization (Theorem Family 1b)" }

def node_antipodal_basis_isotropic_equilibrium_witness : NodeMeta :=
  { decl := ``antipodal_basis_isotropic_equilibrium_witness,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 1 WITNESS (ANTIPODAL BASIS ISOTROPIC EQUILIBRIUM): for every D > 0, 2D antipodal basis vectors on S^{D-1} attain meanVec = 0, nematicCov = (1/D) I, and the global unit-sphere minimum 1 + (β²/2)/D for β ≥ 0",
    paper := "Zero-NN Frontier Formalization (Theorem Family 1 non-vacuity witness)" }

def node_nematic_mean_uniformity_directional_deriv : NodeMeta :=
  { decl := ``nematic_mean_uniformity_directional_deriv,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 1C (UNIFORMITY ENERGY SINGLE-SITE DIRECTIONAL DERIVATIVE): for arbitrary γ_m, γ_nem ∈ ℝ, exact HasDerivAt of Φ(z) under z_{i₀} + εδ equals (1/N)⟨γ_m meanVec z + γ_nem (nematicCov z) z_{i₀}, δ⟩",
    paper := "Zero-NN Frontier Formalization (Theorem Family 1c)" }

def node_tangProj_orthogonal : NodeMeta :=
  { decl := ``tangProj_orthogonal,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 2A (TANGENTIAL PROJECTION ORTHOGONALITY): on S^{D-1}, ⟨tangProj z g, z⟩ = 0",
    paper := "Zero-NN Frontier Formalization (Theorem Family 2a)" }

def node_tangProj_ascent_nonneg : NodeMeta :=
  { decl := ``tangProj_ascent_nonneg,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 2B (TANGENTIAL ASCENT & FIRST-ORDER LAGRANGE STATIONARITY): on S^{D-1}, ⟨g, tangProj z g⟩ = ‖tangProj z g‖² ≥ 0, vanishing iff tangProj z g = 0 iff ∃ λ, g = λ z (with unique λ = ⟨g, z⟩)",
    paper := "Zero-NN Frontier Formalization (Theorem Family 2b)" }

def node_retraction_normSq_ge_one : NodeMeta :=
  { decl := ``retraction_normSq_ge_one,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 2C-1 (UNCONDITIONAL NON-SINGULAR SPHERE RETRACTION): on S^{D-1}, ‖z + η tangProj z g‖² = 1 + η²‖tangProj z g‖² ≥ 1 > 0 for all η ∈ ℝ",
    paper := "Zero-NN Frontier Formalization (Theorem Family 2c)" }

def node_retraction_on_sphere : NodeMeta :=
  { decl := ``retraction_on_sphere,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 2C-2 (EXACT UNIT-SPHERE PERSISTENCE OF RETRACTION): normSq (sphereRetract z g η) = 1 unconditionally for all η ∈ ℝ",
    paper := "Zero-NN Frontier Formalization (Theorem Family 2c)" }

def node_retraction_first_order_ascent : NodeMeta :=
  { decl := ``retraction_first_order_ascent,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 2C-3 (FIRST-ORDER & BOUNDED-STEP RETRACTION ASCENT): exact all-η derivative s(1 - aη)/(√(1 + η²s))³ (at η = 0 equaling s with 0 < s ↔ tangProj z g ≠ 0; strictly negative for η > 1/a when a > 0, tangProj z g ≠ 0) and for tangProj z g ≠ 0, η > 0 sharp strict ascent iff η(a² - s) < 2a when a > 0",
    paper := "Zero-NN Frontier Formalization (Theorem Family 2c)" }

def node_frozen_bath_zero_anchor_drift : NodeMeta :=
  { decl := ``frozen_bath_zero_anchor_drift,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 2D-1 (FROZEN-BATH ZERO ANCHOR DRIFT): T-step decoupled frozen-bath online updates preserve all anchor coordinates, meanVec anc, and nematicCov anc identically",
    paper := "Zero-NN Frontier Formalization (Theorem Family 2d)" }

def node_frozen_bath_retracted_query_persistence : NodeMeta :=
  { decl := ``frozen_bath_retracted_query_persistence,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 2D-2 (FROZEN-BATH RETRACTED QUERY SPHERE PERSISTENCE): T-step retracted online query insertion keeps anchors frozen and query on S^{D-1}",
    paper := "Zero-NN Frontier Formalization (Theorem Family 2d)" }

def node_nystrom_operator_lipschitz : NodeMeta :=
  { decl := ``nystrom_operator_lipschitz,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 2D-3 (MATRIX-VECTOR FROBENIUS LIPSCHITZ STABILITY FOR NYSTRÖM EXTENSION): ‖Pᵀ k₁ - Pᵀ k₂‖² ≤ ‖P‖_F² · ‖k₁ - k₂‖² (and square-root Lipschitz form) via Cauchy-Schwarz",
    paper := "Zero-NN Frontier Formalization (Theorem Family 2d)" }

def node_nystrom_lipschitz_rank1_sharp : NodeMeta :=
  { decl := ``nystrom_lipschitz_rank1_sharp,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 2D WITNESS (RANK-1 SHARPNESS OF FROBENIUS LIPSCHITZ BOUND): exact equality ‖Pᵀ u‖² = ‖P‖_F² ‖u‖² attained for rank-1 P = u vᵀ",
    paper := "Zero-NN Frontier Formalization (Theorem Family 2d sharpness witness)" }

def node_gramAut_subgroup : NodeMeta :=
  { decl := ``gramAut_subgroup,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 3A (GRAM AUTOMORPHISM SUBGROUP & ZERO-LOSS GW EQUIVALENCE): gramAut G ≤ Perm α is closed under 1, *, ⁻¹ and equals the zero set of discrete GW quadratic distortion gwQuadraticLoss G",
    paper := "Zero-NN Frontier Formalization (Theorem Family 3a)" }

def node_block_domain_swap_obstruction : NodeMeta :=
  { decl := ``block_domain_swap_obstruction,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 3B (BLOCK DOMAIN-SWAP GAUGE-SYMMETRY OBSTRUCTION): on Fin K × Fin m (m > 0), every domain-symmetric kernel embeds S_K injectively into gramAut G with K! ≤ |gramAut G| (> 1 for K ≥ 2, ≥ 120 for K = 5)",
    paper := "Zero-NN Frontier Formalization (Theorem Family 3b)" }

def node_domain_symmetric_gram_witness : NodeMeta :=
  { decl := ``domain_symmetric_gram_witness,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 3 WITNESS (EUCLIDEAN DOMAIN-SYMMETRIC GRAM KERNEL WITH EXACT K! TIGHTNESS): explicit ℝ^K point cloud induces a separated domain-symmetric Gram matrix attaining exact equality |gramAut G| = K! for m > 0",
    paper := "Zero-NN Frontier Formalization (Theorem Family 3 non-vacuity & tightness witness)" }

def node_one_anchor_per_domain_breaks_swap_symmetry : NodeMeta :=
  { decl := ``one_anchor_per_domain_breaks_swap_symmetry,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 3C (SHARP ANCHOR SYMMETRY-BREAKING THRESHOLD): fixing one anchor in all K (or K - 1) domains forces π = 1, while any two unanchored domains admit nontrivial swap in gramAut G",
    paper := "Zero-NN Frontier Formalization (Theorem Family 3c)" }

def node_domain_separated_anchors_prevent_cross_domain_leakage : NodeMeta :=
  { decl := ``domain_separated_anchors_prevent_cross_domain_leakage,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 3D (GLOBAL ZERO CROSS-DOMAIN LEAKAGE FOR ARBITRARY GRAM AUTOMORPHISMS): under separated domain-symmetric kernels, any σ ∈ gramAut G fixing ≥ K - 1 domain anchors keeps every entity in its own domain",
    paper := "Zero-NN Frontier Formalization (Theorem Family 3d)" }

def node_ortho_preserves_frobSq : NodeMeta :=
  { decl := ``ortho_preserves_frobSq,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 4A (ORTHOGONAL GROUP CHARACTERIZATION & FROBENIUS INVARIANCE): O(D) equivalences (RᵀR = 1, RRᵀ = 1, orthonormal columns) and ‖X R‖_F² = ‖X Rᵀ‖_F² = ‖X‖_F²",
    paper := "Zero-NN Frontier Formalization (Theorem Family 4a)" }

def node_frob_triangle_bound : NodeMeta :=
  { decl := ``frob_triangle_bound,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 4B-0 (GENERAL MATRIX FROBENIUS TRIANGLE & QUADRATIC BOUNDS): √‖A - B‖_F² ≤ √‖A - C‖_F² + √‖B - C‖_F² and ‖A - B‖_F² ≤ 2‖A - C‖_F² + 2‖B - C‖_F²",
    paper := "Zero-NN Frontier Formalization (Theorem Family 4b)" }

def node_cross_modal_procrustes_transfer_bound : NodeMeta :=
  { decl := ``cross_modal_procrustes_transfer_bound,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 4B (CROSS-MODAL ORTHOGONAL ALIGNMENT COMPOSITION & TRIANGLE TRANSFER BOUND): for any R_A, R_B ∈ O(D), R_AB = R_A R_Bᵀ ∈ O(D) satisfies √‖X_A R_AB - X_B‖_F² ≤ √‖X_A R_A - U‖_F² + √‖X_B R_B - U‖_F²",
    paper := "Zero-NN Frontier Formalization (Theorem Family 4b)" }

def node_orthoProjector_grassmann_transfer_bound : NodeMeta :=
  { decl := ``orthoProjector_grassmann_transfer_bound,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 4C (ORTHOGONAL SUBSPACE PROJECTOR GRASSMANN CHORDAL, EQUALITY IFF & TRIANGLE BOUND): P = QQᵀ is O(r)-invariant with ‖P‖_F² = r, ‖P_A - P_B‖_F² = 2(r - ‖Q_Aᵀ Q_B‖_F²), P_A = P_B ↔ ‖Q_Aᵀ Q_B‖_F² = r ↔ ∃ R ∈ O(r), Q_B = Q_A R, and triangle bound",
    paper := "Zero-NN Frontier Formalization (Theorem Family 4c)" }

def node_orthoProjector_nonvacuity_witness : NodeMeta :=
  { decl := ``orthoProjector_nonvacuity_witness,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FAMILY 4C WITNESS (EXACT ORTHONORMAL FRAME EXISTENCE IFF & NONTRIVIAL PAIR): (∃ Q : Fin D × Fin r, QᵀQ = 1) ↔ r ≤ D, plus nontrivial D=2, r=1 pair with P_A ≠ P_B, ‖Q_Aᵀ Q_B‖_F² = 0, and ‖P_A - P_B‖_F² = 2",
    paper := "Zero-NN Frontier Formalization (Theorem Family 4c non-vacuity witness)" }

end RegisteredNodes

end Foundation.Rung0.ZeroNNFrontier

#print axioms Foundation.Rung0.ZeroNNFrontier.infonce_second_order_eq_mean_plus_nematic
#print axioms Foundation.Rung0.ZeroNNFrontier.frobSq_traceless_pythagorean
#print axioms Foundation.Rung0.ZeroNNFrontier.nematic_cov_frobSq_lower_bound
#print axioms Foundation.Rung0.ZeroNNFrontier.unit_sphere_nematic_isotropy_bound
#print axioms Foundation.Rung0.ZeroNNFrontier.isotropic_nematicCov_requires_card_ge_dim
#print axioms Foundation.Rung0.ZeroNNFrontier.antipodal_basis_isotropic_equilibrium_witness
#print axioms Foundation.Rung0.ZeroNNFrontier.nematic_mean_uniformity_directional_deriv
#print axioms Foundation.Rung0.ZeroNNFrontier.tangProj_orthogonal
#print axioms Foundation.Rung0.ZeroNNFrontier.tangProj_ascent_nonneg
#print axioms Foundation.Rung0.ZeroNNFrontier.retraction_normSq_ge_one
#print axioms Foundation.Rung0.ZeroNNFrontier.retraction_on_sphere
#print axioms Foundation.Rung0.ZeroNNFrontier.retraction_first_order_ascent
#print axioms Foundation.Rung0.ZeroNNFrontier.frozen_bath_zero_anchor_drift
#print axioms Foundation.Rung0.ZeroNNFrontier.frozen_bath_retracted_query_persistence
#print axioms Foundation.Rung0.ZeroNNFrontier.nystrom_operator_lipschitz
#print axioms Foundation.Rung0.ZeroNNFrontier.nystrom_lipschitz_rank1_sharp
#print axioms Foundation.Rung0.ZeroNNFrontier.gramAut_subgroup
#print axioms Foundation.Rung0.ZeroNNFrontier.block_domain_swap_obstruction
#print axioms Foundation.Rung0.ZeroNNFrontier.domain_symmetric_gram_witness
#print axioms Foundation.Rung0.ZeroNNFrontier.one_anchor_per_domain_breaks_swap_symmetry
#print axioms Foundation.Rung0.ZeroNNFrontier.domain_separated_anchors_prevent_cross_domain_leakage
#print axioms Foundation.Rung0.ZeroNNFrontier.ortho_preserves_frobSq
#print axioms Foundation.Rung0.ZeroNNFrontier.frob_triangle_bound
#print axioms Foundation.Rung0.ZeroNNFrontier.cross_modal_procrustes_transfer_bound
#print axioms Foundation.Rung0.ZeroNNFrontier.orthoProjector_grassmann_transfer_bound
#print axioms Foundation.Rung0.ZeroNNFrontier.orthoProjector_nonvacuity_witness
