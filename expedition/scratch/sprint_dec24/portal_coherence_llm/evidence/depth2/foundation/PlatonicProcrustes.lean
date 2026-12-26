/-
Rung 0 (substrate) — Gram-Matrix Rigidity (Unique Linear Isometry on the Span),
Real Square SVD & Orthogonal Procrustes Global Optimality over `O(d)`,
Global Scalar Least-Squares & Mapped-Norm Scale Optimality, and Pythagorean
`1 / M` Averaging Identity for Pairwise-Orthogonal Perturbations.

This module proves core geometric and optimization theorems for real inner-product
representations:

WHAT IS PROVEN (kernel-checked; Mathlib + Foundation.Meta only, zero `sorry`):
1. **Gram-Matrix Invariance & Rigidity (`span(range a) ≃ₗᵢ[ℝ] span(range b)`):**
   - `gram_invariant_of_linearIsometryEquiv` & `dist_invariant_of_linearIsometryEquiv`:
     Every linear isometry equivalence `R : E ≃ₗᵢ[ℝ] F` preserves all pairwise inner
     products (the Gram matrix) and all pairwise Euclidean distances.
   - `platonic_rotation_exists_on_span`, `platonic_rotation_unique_on_span`, &
     `platonic_isometry_existsUnique_iff_gram_eq`:
     Two point clouds `a : ι → E` and `b : ι → F` have identical pairwise Gram matrices
     (`∀ i j, ⟪a i, a j⟫ = ⟪b i, b j⟫`) IF AND ONLY IF there exists a UNIQUE linear
     isometry equivalence `R : span(range a) ≃ₗᵢ[ℝ] span(range b)` sending `a i ↦ b i`
     for every `i`.
2. **Real Square SVD & Exact Orthogonal Procrustes Global Optimality over `O(d)`:**
   - `isOrthogonal_iff_mem_orthogonalGroup` & `isOrthogonal_iff_transpose_mul_self`:
     Identifies `IsOrthogonal Q` with Mathlib's `Matrix.orthogonalGroup (Fin d) ℝ`
     (noting that on finite `Fin d`, `Qᵀ * Q = 1` alone already implies `Q * Qᵀ = 1`).
   - `frobSq_sub_eq_add_sub_two_trace`, `orthogonal_diag_le_one`,
     `trace_mul_svd_le_sum_sv`, & `orthogonal_procrustes_optimal`:
     Whenever `Bᵀ * A = U * diag(σ) * Vᵀ` with `U, V ∈ O(d)` and `σ ≥ 0`, the orthogonal
     matrix `Q⋆ = U * Vᵀ ∈ O(d)` (which may be an improper `det = -1` orthogonal map)
     globally minimizes `‖A Qᵀ - B‖_F²` over ALL `Q ∈ O(d)`.
   - `exists_real_svd` & `exists_orthogonal_procrustes_minimizer`:
     Constructs a real square SVD `M = U * diag(σ) * Vᵀ` (`U, V ∈ O(d)`, `σ ≥ 0`) for
     EVERY `d × d` real matrix `M` from the spectral theorem on `Mᵀ * M`, yielding an
     unconditional existence theorem for a global Procrustes minimizer `Q⋆ ∈ O(d)` for
     any equal-width matrices `A, B : Matrix (Fin n) (Fin d) ℝ`.
3. **Exact Global Scalar Least-Squares Scaling & Mapped-Norm Suboptimality:**
   - `sqError_scale_identity`, `optimal_scale_minimizes_sqError`,
     `optimal_scale_strictly_minimizes_sqError`, & `optimal_scale_unique`:
     For arbitrary `x, y : ι → E` with `∑ ‖x i‖² > 0`, `s* = (∑ ⟪x_i, y_i⟫) / (∑ ‖x_i‖²)`
     is the UNIQUE global minimizer of `∑ ‖s • x_i - y_i‖²` (strict inequality for `s ≠ s*`).
   - `mapped_scale_strictly_beats_unprojected_norm_scale`:
     For any linear map `R : E →ₗ[ℝ] F` (such as a rank-truncated partial isometry) that
     strictly contracts total energy `0 < ∑ ‖R (a i)‖² < ∑ ‖a i‖²` with nonzero cross-term
     `∑ ⟪R (a i), b i⟫ ≠ 0`, the true mapped-norm scale strictly lowers squared alignment
     error compared to the unprojected-norm scale `(∑ ⟪R (a i), b i⟫) / (∑ ‖a i‖²)`.
   - `frobenius_scale_matches_energy` & `abs_optimal_scale_le_frobenius_scale`:
     The Frobenius energy-matching scalar `s_F = √((∑ ‖y_i‖²) / (∑ ‖x_i‖²))` matches total
     squared norm identically and satisfies `|s*| ≤ s_F` by Cauchy–Schwarz.
4. **Pythagorean `1 / M` Averaging Identity for Pairwise-Orthogonal Perturbations:**
   - `centroid_orthogonal_noise_general`, `centroid_orthogonal_noise_contraction`,
     `centroid_strictly_beats_single_donor`, & `centroid_orthogonal_noise_witness`:
     For `M ≥ 1` vectors `c + e_m` with pairwise-orthogonal perturbations `e_m`, the
     unweighted average satisfies `‖c_hat - c‖² = (∑ ‖e_m‖²) / M²` (and `σ² / M` when
     `‖e_m‖² = σ²`, strictly below `σ²` for `M ≥ 2`, `σ² > 0`), with an explicit
     non-vacuity witness in `EuclideanSpace ℝ (Fin M)`.

HARD BOUNDARY (do not round up):
- Proves exact deterministic algebraic, geometric, and optimization identities.
- Orthogonal maps `O(d)` and linear isometries `E ≃ₗᵢ[ℝ] F` include reflections
  (`det = -1`), NOT exclusively proper rotations `SO(d)` (no Kabsch `det = +1` constraint
  is enforced here). Legacy names `platonic_rotation_*` are kept for API compatibility.
- Section 2 treats equal-width matrices `A, B : Matrix (Fin n) (Fin d) ℝ`. Singular values
  `σ` in `exists_real_svd` are unsorted, and neither the SVD nor the Procrustes minimizer
  `Q⋆ ∈ O(d)` is unique in general (e.g., when `Bᵀ * A` is rank-deficient).
- In Section 4, `M` pairwise-orthogonal vectors of strictly positive squared norm `σ² > 0`
  exist only when `Module.rank ℝ E ≥ M` (for finite-dimensional `E`, `Module.finrank ℝ E ≥ M`);
  in particular `centroid_strictly_beats_single_donor` has vacuous hypotheses whenever
  `Module.rank ℝ E < M` (e.g., in 1D spaces). `centroid_orthogonal_noise_witness` provides
  a concrete non-vacuity witness in `EuclideanSpace ℝ (Fin M)`.
- Does NOT prove that empirically trained systems converge to identical Gram matrices or
  have pairwise-orthogonal idiosyncratic errors.
- `NodeMeta.imports := []` follows `Foundation.Meta.NodeMeta.imports` (external carried
  results only; Lean-level dependencies are tracked mechanically by `Tools/GenViews.lean`).
-/
import Mathlib
import Foundation.Meta

namespace Foundation.Rung0.PlatonicProcrustes

open Foundation.Meta Finset Matrix
open scoped RealInnerProductSpace

/-! ## 1. Gram-Matrix Invariance & Rigidity (Unique Linear Isometry on the Span) -/

section GramRigidity

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every linear isometry equivalence preserves the entire pairwise Gram matrix. -/
theorem gram_invariant_of_linearIsometryEquiv (R : E ≃ₗᵢ[ℝ] F) (a : ι → E) (i j : ι) :
    inner ℝ (R (a i)) (R (a j)) = inner ℝ (a i) (a j) :=
  R.inner_map_map (a i) (a j)

/-- Every linear isometry equivalence preserves all pairwise Euclidean distances. -/
theorem dist_invariant_of_linearIsometryEquiv (R : E ≃ₗᵢ[ℝ] F) (a : ι → E) (i j : ι) :
    dist (R (a i)) (R (a j)) = dist (a i) (a j) :=
  R.isometry.dist_eq (a i) (a j)

/-- Equal Gram matrices force identical inner products on all finite linear combinations. -/
theorem inner_finsupp_eq_of_gram_eq
    {a : ι → E} {b : ι → F}
    (hgram : ∀ i j, inner ℝ (a i) (a j) = inner ℝ (b i) (b j))
    (c d : ι →₀ ℝ) :
    inner ℝ (Finsupp.linearCombination ℝ a c) (Finsupp.linearCombination ℝ a d) =
      inner ℝ (Finsupp.linearCombination ℝ b c) (Finsupp.linearCombination ℝ b d) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [inner_smul_left, inner_smul_right, conj_trivial, hgram i j]

/-- Equal Gram matrices force identical squared norms on all finite linear combinations. -/
theorem norm_sq_finsupp_eq_of_gram_eq
    {a : ι → E} {b : ι → F}
    (hgram : ∀ i j, inner ℝ (a i) (a j) = inner ℝ (b i) (b j))
    (c : ι →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ a c‖ ^ 2 = ‖Finsupp.linearCombination ℝ b c‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact inner_finsupp_eq_of_gram_eq hgram c c

/-- Equal Gram matrices force identical norms on all finite linear combinations. -/
theorem norm_finsupp_eq_of_gram_eq
    {a : ι → E} {b : ι → F}
    (hgram : ∀ i j, inner ℝ (a i) (a j) = inner ℝ (b i) (b j))
    (c : ι →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ a c‖ = ‖Finsupp.linearCombination ℝ b c‖ := by
  have hsq := norm_sq_finsupp_eq_of_gram_eq hgram c
  nlinarith [norm_nonneg (Finsupp.linearCombination ℝ a c),
             norm_nonneg (Finsupp.linearCombination ℝ b c)]

/-- Equal Gram matrices preserve linear dependence relations identically. -/
theorem linearComb_eq_zero_iff_of_gram_eq
    {a : ι → E} {b : ι → F}
    (hgram : ∀ i j, inner ℝ (a i) (a j) = inner ℝ (b i) (b j))
    (c : ι →₀ ℝ) :
    Finsupp.linearCombination ℝ a c = 0 ↔ Finsupp.linearCombination ℝ b c = 0 := by
  constructor
  · intro h
    rw [← norm_eq_zero] at h ⊢
    rwa [← norm_finsupp_eq_of_gram_eq hgram c]
  · intro h
    rw [← norm_eq_zero] at h ⊢
    rwa [norm_finsupp_eq_of_gram_eq hgram c]

private lemma exists_finsupp_of_mem_span_range {a : ι → E}
    (x : Submodule.span ℝ (Set.range a)) :
    ∃ c : ι →₀ ℝ, Finsupp.linearCombination ℝ a c = x.1 := by
  have hx : x.1 ∈ LinearMap.range (Finsupp.linearCombination ℝ a) := by
    rw [Finsupp.range_linearCombination]
    exact x.2
  exact hx

/-- **Gram-Matrix Rigidity (Existence of Linear Isometry Equivalence on the Span).**
If two representations `a : ι → E` and `b : ι → F` have identical Gram matrices
(`∀ i j, ⟪a i, a j⟫ = ⟪b i, b j⟫`), then there exists a linear isometry equivalence
`R : span(range a) ≃ₗᵢ[ℝ] span(range b)` sending every `a i` to `b i`.
(Note: `R` is an orthogonal linear isometry between subspaces and may include reflections;
the name `platonic_rotation_exists_on_span` is retained for downstream compatibility.) -/
theorem platonic_rotation_exists_on_span
    (a : ι → E) (b : ι → F)
    (hgram : ∀ i j, inner ℝ (a i) (a j) = inner ℝ (b i) (b j)) :
    ∃ R : Submodule.span ℝ (Set.range a) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range b),
      ∀ i, (R ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩).1 = b i := by
  classical
  let toFun : Submodule.span ℝ (Set.range a) → Submodule.span ℝ (Set.range b) := fun x =>
    let c := (exists_finsupp_of_mem_span_range x).choose
    ⟨Finsupp.linearCombination ℝ b c, by
      rw [← Finsupp.range_linearCombination]
      exact ⟨c, rfl⟩⟩
  have htoFun_spec : ∀ (c : ι →₀ ℝ) (x : Submodule.span ℝ (Set.range a)),
      Finsupp.linearCombination ℝ a c = x.1 →
      (toFun x).1 = Finsupp.linearCombination ℝ b c := by
    intro c x hc
    dsimp only [toFun]
    set c₀ := (exists_finsupp_of_mem_span_range x).choose
    have hc₀ : Finsupp.linearCombination ℝ a c₀ = x.1 :=
      (exists_finsupp_of_mem_span_range x).choose_spec
    have hdiff : Finsupp.linearCombination ℝ a (c₀ - c) = 0 := by
      rw [map_sub, hc₀, hc, sub_self]
    have hdiffb : Finsupp.linearCombination ℝ b (c₀ - c) = 0 :=
      (linearComb_eq_zero_iff_of_gram_eq hgram (c₀ - c)).mp hdiff
    rw [map_sub] at hdiffb
    exact sub_eq_zero.mp hdiffb

  have hgram_symm : ∀ i j, inner ℝ (b i) (b j) = inner ℝ (a i) (a j) :=
    fun i j => (hgram i j).symm
  let invFun : Submodule.span ℝ (Set.range b) → Submodule.span ℝ (Set.range a) := fun y =>
    let c := (exists_finsupp_of_mem_span_range y).choose
    ⟨Finsupp.linearCombination ℝ a c, by
      rw [← Finsupp.range_linearCombination]
      exact ⟨c, rfl⟩⟩
  have hinvFun_spec : ∀ (c : ι →₀ ℝ) (y : Submodule.span ℝ (Set.range b)),
      Finsupp.linearCombination ℝ b c = y.1 →
      (invFun y).1 = Finsupp.linearCombination ℝ a c := by
    intro c y hc
    dsimp only [invFun]
    set c₀ := (exists_finsupp_of_mem_span_range y).choose
    have hc₀ : Finsupp.linearCombination ℝ b c₀ = y.1 :=
      (exists_finsupp_of_mem_span_range y).choose_spec
    have hdiff : Finsupp.linearCombination ℝ b (c₀ - c) = 0 := by
      rw [map_sub, hc₀, hc, sub_self]
    have hdiffa : Finsupp.linearCombination ℝ a (c₀ - c) = 0 :=
      (linearComb_eq_zero_iff_of_gram_eq hgram_symm (c₀ - c)).mp hdiff
    rw [map_sub] at hdiffa
    exact sub_eq_zero.mp hdiffa

  let R : Submodule.span ℝ (Set.range a) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range b) :=
    { toFun := toFun
      invFun := invFun
      map_add' := fun x y => by
        obtain ⟨cx, hcx⟩ := exists_finsupp_of_mem_span_range x
        obtain ⟨cy, hcy⟩ := exists_finsupp_of_mem_span_range y
        apply Subtype.ext
        have hxy : Finsupp.linearCombination ℝ a (cx + cy) = (x + y).1 := by
          rw [map_add, hcx, hcy]; rfl
        rw [htoFun_spec (cx + cy) (x + y) hxy, map_add,
            ← htoFun_spec cx x hcx, ← htoFun_spec cy y hcy]
        rfl
      map_smul' := fun r x => by
        obtain ⟨cx, hcx⟩ := exists_finsupp_of_mem_span_range x
        apply Subtype.ext
        have hrx : Finsupp.linearCombination ℝ a (r • cx) = (r • x).1 := by
          rw [map_smul, hcx]; rfl
        rw [htoFun_spec (r • cx) (r • x) hrx, map_smul, ← htoFun_spec cx x hcx]
        rfl
      left_inv := fun x => by
        obtain ⟨cx, hcx⟩ := exists_finsupp_of_mem_span_range x
        apply Subtype.ext
        have htx : Finsupp.linearCombination ℝ b cx = (toFun x).1 :=
          (htoFun_spec cx x hcx).symm
        rw [hinvFun_spec cx (toFun x) htx, hcx]
      right_inv := fun y => by
        obtain ⟨cy, hcy⟩ := exists_finsupp_of_mem_span_range y
        apply Subtype.ext
        have hty : Finsupp.linearCombination ℝ a cy = (invFun y).1 :=
          (hinvFun_spec cy y hcy).symm
        rw [htoFun_spec cy (invFun y) hty, hcy]
      norm_map' := fun x => by
        obtain ⟨cx, hcx⟩ := exists_finsupp_of_mem_span_range x
        change ‖(toFun x).1‖ = ‖x.1‖
        rw [htoFun_spec cx x hcx, ← hcx]
        exact (norm_finsupp_eq_of_gram_eq hgram cx).symm }

  refine ⟨R, fun i => ?_⟩
  have hsingle : Finsupp.linearCombination ℝ a (Finsupp.single i (1 : ℝ)) = a i := by
    simp
  have hres := htoFun_spec (Finsupp.single i 1) ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩ hsingle
  change (toFun ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩).1 = b i
  simpa using hres

/-- **Uniqueness of the Linear Isometry on the Span.**
Any two linear isometry equivalences between `span(range a)` and `span(range b)` that agree
on all generators `a i` are identically equal everywhere on the span (no Gram hypothesis
is required for uniqueness). -/
theorem platonic_rotation_unique_on_span
    (a : ι → E) (b : ι → F)
    (R₁ R₂ : Submodule.span ℝ (Set.range a) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range b))
    (h1 : ∀ i, (R₁ ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩).1 = b i)
    (h2 : ∀ i, (R₂ ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩).1 = b i) :
    R₁ = R₂ := by
  ext x
  obtain ⟨c, hc⟩ := exists_finsupp_of_mem_span_range x
  have hx : x = Finsupp.linearCombination ℝ (fun i => (⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span ℝ (Set.range a))) c := by
    apply Subtype.ext
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hc.symm
  rw [hx]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  have heq : ∀ i, R₁ ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩ = R₂ ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩ := by
    intro i
    apply Subtype.ext
    rw [h1 i, h2 i]
  simp only [heq]

/-- **Full Gram-Matrix Rigidity Characterization (`↔` with `∃!`).**
Two representations `a : ι → E` and `b : ι → F` have identical pairwise Gram matrices
IF AND ONLY IF there exists a UNIQUE linear isometry equivalence
`R : span(range a) ≃ₗᵢ[ℝ] span(range b)` sending `a i ↦ b i` for every `i`. -/
theorem platonic_isometry_existsUnique_iff_gram_eq
    (a : ι → E) (b : ι → F) :
    (∀ i j, inner ℝ (a i) (a j) = inner ℝ (b i) (b j)) ↔
      ∃! R : Submodule.span ℝ (Set.range a) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range b),
        ∀ i, (R ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩).1 = b i := by
  constructor
  · intro hgram
    obtain ⟨R, hR⟩ := platonic_rotation_exists_on_span a b hgram
    exact ⟨R, hR, fun R' hR' => platonic_rotation_unique_on_span a b R' R hR' hR⟩
  · rintro ⟨R, hR, _⟩ i j
    have hinner := R.inner_map_map
      ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩ ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩
    change inner ℝ (R ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩).1
        (R ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩).1 = inner ℝ (a i) (a j) at hinner
    rw [hR i, hR j] at hinner
    exact hinner.symm

end GramRigidity

/-! ## 2. Real Square SVD & Exact Orthogonal Procrustes Global Optimality over `O(d)` -/

section OrthogonalProcrustes

variable {n d : ℕ}

/-- Real orthogonal matrix predicate: `Qᵀ * Q = 1 ∧ Q * Qᵀ = 1`.
Note: on finite `Fin d`, either conjunct implies the other (`isOrthogonal_iff_transpose_mul_self`),
and `IsOrthogonal Q` is equivalent to membership in Mathlib's `Matrix.orthogonalGroup (Fin d) ℝ`. -/
def IsOrthogonal (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ Q * Qᵀ = 1

/-- On finite `Fin d`, `Qᵀ * Q = 1` alone is equivalent to `IsOrthogonal Q`. -/
theorem isOrthogonal_iff_transpose_mul_self (Q : Matrix (Fin d) (Fin d) ℝ) :
    IsOrthogonal Q ↔ Qᵀ * Q = 1 :=
  ⟨fun h => h.1, fun h => ⟨h, mul_eq_one_comm.mp h⟩⟩

/-- On finite `Fin d`, `Q * Qᵀ = 1` alone is equivalent to `IsOrthogonal Q`. -/
theorem isOrthogonal_iff_mul_transpose_self (Q : Matrix (Fin d) (Fin d) ℝ) :
    IsOrthogonal Q ↔ Q * Qᵀ = 1 :=
  ⟨fun h => h.2, fun h => ⟨mul_eq_one_comm.mp h, h⟩⟩

/-- Exact bridge to Mathlib's `Matrix.orthogonalGroup (Fin d) ℝ`. -/
theorem isOrthogonal_iff_mem_orthogonalGroup (Q : Matrix (Fin d) (Fin d) ℝ) :
    IsOrthogonal Q ↔ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  exact isOrthogonal_iff_mul_transpose_self Q

/-- The product `U * Vᵀ` of two orthogonal matrices is orthogonal. -/
theorem isOrthogonal_mul_transpose
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : IsOrthogonal U) (hV : IsOrthogonal V) :
    IsOrthogonal (U * Vᵀ) := by
  constructor
  · calc (U * Vᵀ)ᵀ * (U * Vᵀ)
        = V * (Uᵀ * U) * Vᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = V * 1 * Vᵀ := by rw [hU.1]
      _ = V * Vᵀ := by simp
      _ = 1 := hV.2
  · calc (U * Vᵀ) * (U * Vᵀ)ᵀ
        = U * (Vᵀ * V) * Uᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by rw [hV.1]
      _ = U * Uᵀ := by simp
      _ = 1 := hU.2

/-- Squared Frobenius norm of an `n × d` real matrix: `‖X‖_F² = ∑ i, ∑ j, (X i j)²`. -/
def frobSq (X : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin d, (X i j) ^ 2

/-- Squared Frobenius norm equals the trace of `Xᵀ * X`. -/
theorem frobSq_eq_trace_transpose_mul (X : Matrix (Fin n) (Fin d) ℝ) :
    frobSq X = Matrix.trace (Xᵀ * X) := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Right-multiplying by an orthogonal matrix `Qᵀ` preserves squared Frobenius norm. -/
theorem frobSq_mul_transpose_orthogonal
    (A : Matrix (Fin n) (Fin d) ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsOrthogonal Q) :
    frobSq (A * Qᵀ) = frobSq A := by
  rw [frobSq_eq_trace_transpose_mul, frobSq_eq_trace_transpose_mul]
  have h1 : (A * Qᵀ)ᵀ * (A * Qᵀ) = Q * (Aᵀ * A) * Qᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, hQ.1, Matrix.one_mul]

/-- **Exact Frobenius–Trace Expansion for Orthogonal Procrustes.**
For any orthogonal matrix `Q ∈ O(d)`,
  `‖A Qᵀ - B‖_F² = ‖A‖_F² + ‖B‖_F² - 2 * tr(Qᵀ * (Bᵀ * A))`. -/
theorem frobSq_sub_eq_add_sub_two_trace
    (A B : Matrix (Fin n) (Fin d) ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsOrthogonal Q) :
    frobSq (A * Qᵀ - B) = frobSq A + frobSq B - 2 * Matrix.trace (Qᵀ * (Bᵀ * A)) := by
  have hexp : frobSq (A * Qᵀ - B) =
      frobSq (A * Qᵀ) + frobSq B - 2 * ∑ i : Fin n, ∑ j : Fin d, (A * Qᵀ) i j * B i j := by
    simp only [frobSq, Matrix.sub_apply]
    have hpt : ∀ i j, ((A * Qᵀ) i j - B i j) ^ 2 =
        (A * Qᵀ) i j ^ 2 + B i j ^ 2 - 2 * ((A * Qᵀ) i j * B i j) := fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, frobSq_mul_transpose_orthogonal A hQ]
  congr 1
  congr 1
  have hcross : ∑ i : Fin n, ∑ j : Fin d, (A * Qᵀ) i j * B i j =
      Matrix.trace (Bᵀ * (A * Qᵀ)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hcross, ← Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- Every diagonal entry of an orthogonal matrix satisfies `W k k ≤ 1`. -/
theorem orthogonal_diag_le_one
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W * Wᵀ = 1) (k : Fin d) :
    W k k ≤ 1 := by
  have hrow : ∑ j : Fin d, (W k j) ^ 2 = 1 := by
    have hkk := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k k) hW
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
    convert hkk using 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsq_le : (W k k) ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (W k j)) (Finset.mem_univ k)
  nlinarith

/-- **SVD Orthogonal Trace Upper Bound (Special Case of von Neumann's Trace Inequality).**
For orthogonal `U, V, Q ∈ O(d)` and nonnegative singular values `σ ≥ 0`,
  `tr(Qᵀ * (U * diag(σ) * Vᵀ)) ≤ ∑ k, σ k`. -/
theorem trace_mul_svd_le_sum_sv
    {U V Q : Matrix (Fin d) (Fin d) ℝ} (σ : Fin d → ℝ)
    (hU : IsOrthogonal U) (hV : IsOrthogonal V) (hQ : IsOrthogonal Q)
    (hσ : ∀ k, 0 ≤ σ k) :
    Matrix.trace (Qᵀ * (U * Matrix.diagonal σ * Vᵀ)) ≤ ∑ k : Fin d, σ k := by
  let W : Matrix (Fin d) (Fin d) ℝ := Vᵀ * Qᵀ * U
  have hW : W * Wᵀ = 1 := by
    dsimp only [W]
    calc (Vᵀ * Qᵀ * U) * (Vᵀ * Qᵀ * U)ᵀ
        = Vᵀ * (Qᵀ * (U * Uᵀ) * Q) * V := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * (Qᵀ * 1 * Q) * V := by rw [hU.2]
      _ = Vᵀ * (Qᵀ * Q) * V := by simp [Matrix.mul_assoc]
      _ = Vᵀ * 1 * V := by rw [hQ.1]
      _ = Vᵀ * V := by simp
      _ = 1 := hV.1
  have htr : Matrix.trace (Qᵀ * (U * Matrix.diagonal σ * Vᵀ)) =
      Matrix.trace (W * Matrix.diagonal σ) := by
    dsimp only [W]
    calc Matrix.trace (Qᵀ * (U * Matrix.diagonal σ * Vᵀ))
        = Matrix.trace ((Qᵀ * U * Matrix.diagonal σ) * Vᵀ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Vᵀ * (Qᵀ * U * Matrix.diagonal σ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Vᵀ * Qᵀ * U) * Matrix.diagonal σ) := by simp [Matrix.mul_assoc]
  rw [htr]
  have hdiag : Matrix.trace (W * Matrix.diagonal σ) = ∑ k : Fin d, W k k * σ k := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [hdiag]
  refine Finset.sum_le_sum fun k _ => ?_
  have hwk : W k k ≤ 1 := orthogonal_diag_le_one hW k
  nlinarith [hσ k]

/-- Equality is attained at `Q⋆ = U * Vᵀ ∈ O(d)`. -/
theorem trace_mul_svd_eq_at_UVt
    {U V : Matrix (Fin d) (Fin d) ℝ} (σ : Fin d → ℝ)
    (hU : IsOrthogonal U) (hV : IsOrthogonal V) :
    Matrix.trace ((U * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ)) = ∑ k : Fin d, σ k := by
  have h1 : (U * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ) =
      (V * Matrix.diagonal σ) * Vᵀ := by
    calc (U * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ)
        = V * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = V * 1 * Matrix.diagonal σ * Vᵀ := by rw [hU.1]
      _ = (V * Matrix.diagonal σ) * Vᵀ := by simp [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV.1, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal]

/-- **Orthogonal Procrustes Global Optimality Theorem (Explicit SVD Form).**
Whenever the cross-covariance `Bᵀ * A` has a real SVD `Bᵀ * A = U * diag(σ) * Vᵀ`
with orthogonal `U, V ∈ O(d)` and `σ ≥ 0`, the closed-form orthogonal alignment
`Q⋆ = U * Vᵀ ∈ O(d)` (reflections included) is a **global minimizer** of the squared
Frobenius alignment error `‖A Qᵀ - B‖_F²` over ALL orthogonal matrices `Q ∈ O(d)`. -/
theorem orthogonal_procrustes_optimal
    (A B : Matrix (Fin n) (Fin d) ℝ)
    {U V Q : Matrix (Fin d) (Fin d) ℝ} (σ : Fin d → ℝ)
    (hU : IsOrthogonal U) (hV : IsOrthogonal V) (hQ : IsOrthogonal Q)
    (hσ : ∀ k, 0 ≤ σ k)
    (hSVD : Bᵀ * A = U * Matrix.diagonal σ * Vᵀ) :
    frobSq (A * (U * Vᵀ)ᵀ - B) ≤ frobSq (A * Qᵀ - B) := by
  have hUV : IsOrthogonal (U * Vᵀ) := isOrthogonal_mul_transpose hU hV
  rw [frobSq_sub_eq_add_sub_two_trace A B hUV, frobSq_sub_eq_add_sub_two_trace A B hQ, hSVD]
  rw [trace_mul_svd_eq_at_UVt σ hU hV]
  have hle := trace_mul_svd_le_sum_sv σ hU hV hQ hσ
  linarith

/-- **Existence of Real Square Singular Value Decomposition (SVD).**
Every real square matrix `M : Matrix (Fin d) (Fin d) ℝ` admits a decomposition
`M = U * diag(σ) * Vᵀ` with `U, V ∈ O(d)` and `σ k ≥ 0` for all `k`.
Constructed directly from Mathlib's spectral theorem on the symmetric PSD matrix `Mᵀ * M`. -/
theorem exists_real_svd (M : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (U V : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ),
      IsOrthogonal U ∧ IsOrthogonal V ∧ (∀ k, 0 ≤ σ k) ∧
      M = U * Matrix.diagonal σ * Vᵀ := by
  classical
  let S : Matrix (Fin d) (Fin d) ℝ := Mᵀ * M
  have hS : S.IsHermitian := by
    simp [S, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul]
  let v := hS.eigenvectorBasis
  let lam := hS.eigenvalues
  have hMv_inner : ∀ i j : Fin d,
      inner ℝ (WithLp.toLp 2 (M *ᵥ (v i : Fin d → ℝ)))
              (WithLp.toLp 2 (M *ᵥ (v j : Fin d → ℝ))) =
        if i = j then lam j else 0 := by
    intro i j
    have h1 : inner ℝ (WithLp.toLp 2 (M *ᵥ (v i : Fin d → ℝ)))
        (WithLp.toLp 2 (M *ᵥ (v j : Fin d → ℝ))) =
        inner ℝ (v i) (WithLp.toLp 2 (S *ᵥ (v j : Fin d → ℝ))) := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, S, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hreorder :
          (∑ r : Fin d, ∑ t : Fin d, ∑ s : Fin d,
              M t r * (v j).ofLp r * (M t s * (v i).ofLp s)) =
          ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d,
              M t r * M t s * (v j).ofLp s * (v i).ofLp r := by
        calc
          (∑ r : Fin d, ∑ t : Fin d, ∑ s : Fin d,
              M t r * (v j).ofLp r * (M t s * (v i).ofLp s))
              = ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d,
                  M t r * (v j).ofLp r * (M t s * (v i).ofLp s) :=
                Finset.sum_congr rfl fun r _ => Finset.sum_comm
          _ = ∑ s : Fin d, ∑ r : Fin d, ∑ t : Fin d,
                  M t r * (v j).ofLp r * (M t s * (v i).ofLp s) :=
                Finset.sum_comm
          _ = ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d,
                  M t r * M t s * (v j).ofLp s * (v i).ofLp r := by
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                  Finset.sum_congr rfl fun t _ => ?_
                ring
      simpa only [mul_assoc] using hreorder
    rw [h1]
    have heig : WithLp.toLp 2 (S *ᵥ (v j : Fin d → ℝ)) = lam j • v j := by
      have h := hS.mulVec_eigenvectorBasis j
      ext r
      have hr := congrFun h r
      simpa [PiLp.smul_apply] using hr
    rw [heig, real_inner_smul_right, (orthonormal_iff_ite.mp v.orthonormal) i j]
    split_ifs <;> ring
  have hlam_nonneg : ∀ k : Fin d, 0 ≤ lam k := by
    intro k
    have hk := hMv_inner k k
    simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hk
    linarith [sq_nonneg ‖WithLp.toLp 2 (M *ᵥ (v k : Fin d → ℝ))‖]
  let σ : Fin d → ℝ := fun k => Real.sqrt (lam k)
  have hσ_nonneg : ∀ k, 0 ≤ σ k := fun k => Real.sqrt_nonneg _
  have hσ_sq : ∀ k, (σ k) ^ 2 = lam k := fun k => Real.sq_sqrt (hlam_nonneg k)
  let Pos := {k : Fin d // 0 < σ k}
  let w : Pos → EuclideanSpace ℝ (Fin d) := fun k =>
    (σ k.1)⁻¹ • WithLp.toLp 2 (M *ᵥ (v k.1 : Fin d → ℝ))
  have hw_orth : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [w, real_inner_smul_left, real_inner_smul_right, hMv_inner i.1 j.1]
    by_cases hij : i = j
    · subst hij
      have hpos : σ i.1 ≠ 0 := ne_of_gt i.2
      simp only [↓reduceIte]
      rw [← hσ_sq i.1]
      field_simp [hpos]
    · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hne]
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range w)
  have hfinW : Module.finrank ℝ W = Fintype.card Pos :=
    finrank_span_eq_card hw_orth.linearIndependent
  have hfinOrth : Module.finrank ℝ Wᗮ = Fintype.card {k : Fin d // ¬ 0 < σ k} := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hcard : Fintype.card Pos + Fintype.card {k : Fin d // ¬ 0 < σ k} = d := by
      have h := Fintype.card_subtype_compl (fun k : Fin d => 0 < σ k)
      have hle : Fintype.card {k : Fin d // 0 < σ k} ≤ d := by
        simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun k : Fin d => 0 < σ k)
      simp only [Pos, Fintype.card_fin] at h ⊢
      omega
    omega
  let eOrth : {k : Fin d // ¬ 0 < σ k} ≃ Fin (Module.finrank ℝ Wᗮ) :=
    Fintype.equivFinOfCardEq hfinOrth.symm
  let bOrth : OrthonormalBasis (Fin (Module.finrank ℝ Wᗮ)) ℝ Wᗮ := stdOrthonormalBasis ℝ Wᗮ
  let u : Fin d → EuclideanSpace ℝ (Fin d) := fun k =>
    if hk : 0 < σ k then w ⟨k, hk⟩ else (bOrth (eOrth ⟨k, hk⟩) : EuclideanSpace ℝ (Fin d))
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : 0 < σ i <;> by_cases hj : 0 < σ j
    · simp only [u, hi, hj, ↓reduceDIte]
      have h := (orthonormal_iff_ite.mp hw_orth) ⟨i, hi⟩ ⟨j, hj⟩
      by_cases hij : i = j
      · subst hij; simpa using h
      · have hne : (⟨i, hi⟩ : Pos) ≠ ⟨j, hj⟩ := fun hh => hij (congrArg Subtype.val hh)
        simpa [hij, hne] using h
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [u, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hwmem : w ⟨i, hi⟩ ∈ W := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have homem : (bOrth (eOrth ⟨j, hj⟩) : EuclideanSpace ℝ (Fin d)) ∈ Wᗮ :=
        (bOrth (eOrth ⟨j, hj⟩)).2
      exact Submodule.inner_right_of_mem_orthogonal hwmem homem
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [u, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hwmem : w ⟨j, hj⟩ ∈ W := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      have homem : (bOrth (eOrth ⟨i, hi⟩) : EuclideanSpace ℝ (Fin d)) ∈ Wᗮ :=
        (bOrth (eOrth ⟨i, hi⟩)).2
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal hwmem homem
    · simp only [u, hi, hj, ↓reduceDIte]
      have h := (orthonormal_iff_ite.mp bOrth.orthonormal) (eOrth ⟨i, hi⟩) (eOrth ⟨j, hj⟩)
      change inner ℝ (bOrth (eOrth ⟨i, hi⟩) : EuclideanSpace ℝ (Fin d))
          (bOrth (eOrth ⟨j, hj⟩) : EuclideanSpace ℝ (Fin d)) = _ at h
      rw [h]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : eOrth ⟨i, hi⟩ ≠ eOrth ⟨j, hj⟩ :=
          fun hh => hij (congrArg Subtype.val (eOrth.injective hh))
        simp [hij, hne]
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => (u k) i
  let V : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => (v k) i
  have hU : IsOrthogonal U := by
    rw [isOrthogonal_iff_transpose_mul_self]
    ext i j
    have hij := (orthonormal_iff_ite.mp hu_orth) i j
    rw [PiLp.inner_apply] at hij
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply,
      RCLike.inner_apply, conj_trivial] at hij ⊢
    rw [← hij]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hV : IsOrthogonal V := by
    rw [isOrthogonal_iff_transpose_mul_self]
    ext i j
    have hij := (orthonormal_iff_ite.mp v.orthonormal) i j
    rw [PiLp.inner_apply] at hij
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply, Matrix.one_apply,
      RCLike.inner_apply, conj_trivial] at hij ⊢
    rw [← hij]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hMV : M * V = U * Matrix.diagonal σ := by
    ext i k
    have hMv_eq : WithLp.toLp 2 (M *ᵥ (v k : Fin d → ℝ)) = σ k • u k := by
      by_cases hk : 0 < σ k
      · simp only [u, hk, ↓reduceDIte, w, smul_smul, mul_inv_cancel₀ (ne_of_gt hk), one_smul]
      · have hσ0 : σ k = 0 := le_antisymm (not_lt.mp hk) (hσ_nonneg k)
        have hlam0 : lam k = 0 := by rw [← hσ_sq k, hσ0]; norm_num
        have hnorm0 : ‖WithLp.toLp 2 (M *ᵥ (v k : Fin d → ℝ))‖ ^ 2 = 0 := by
          have h := hMv_inner k k
          simp only [↓reduceIte, real_inner_self_eq_norm_sq, hlam0] at h
          exact h
        have hvec0 : WithLp.toLp 2 (M *ᵥ (v k : Fin d → ℝ)) = 0 :=
          norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hnorm0)
        rw [hvec0, hσ0, zero_smul]
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) hMv_eq
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, U, V, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    change (M *ᵥ (v k : Fin d → ℝ)) i = (u k) i * σ k
    rw [hi, mul_comm]
  have hM : M = U * Matrix.diagonal σ * Vᵀ := by
    calc M = M * 1 := (Matrix.mul_one M).symm
      _ = M * (V * Vᵀ) := by rw [hV.2]
      _ = (M * V) * Vᵀ := by rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal σ * Vᵀ := by rw [hMV]
  exact ⟨U, V, σ, hU, hV, hσ_nonneg, hM⟩

/-- **Unconditional Existence of a Global Orthogonal Procrustes Minimizer over `O(d)`.**
For ANY equal-width real matrices `A, B : Matrix (Fin n) (Fin d) ℝ`, there exists an
orthogonal matrix `Q⋆ ∈ O(d)` globally minimizing `‖A Qᵀ - B‖_F²` over ALL `Q ∈ O(d)`. -/
theorem exists_orthogonal_procrustes_minimizer (A B : Matrix (Fin n) (Fin d) ℝ) :
    ∃ Qstar : Matrix (Fin d) (Fin d) ℝ,
      IsOrthogonal Qstar ∧
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, IsOrthogonal Q →
        frobSq (A * Qstarᵀ - B) ≤ frobSq (A * Qᵀ - B) := by
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ := exists_real_svd (Bᵀ * A)
  exact ⟨U * Vᵀ, isOrthogonal_mul_transpose hU hV,
    fun Q hQ => orthogonal_procrustes_optimal A B σ hU hV hQ hσ hSVD⟩

end OrthogonalProcrustes

/-! ## 3. Exact Scalar Least-Squares Scale Optimality & Mapped-Norm Suboptimality -/

section ScaleAndCentroid

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact Completing-the-Square Identity for Global Scalar Least-Squares Scaling.**
For any finite family of vectors `x, y : ι → E` with `∑ ‖x i‖² > 0`,
  `∑ ‖s • x_i - y_i‖² = (∑ ‖x_i‖²) (s - s*)² + ∑ ‖s* • x_i - y_i‖²`
where `s* = (∑ ⟪x_i, y_i⟫) / (∑ ‖x_i‖²)`. -/
theorem sqError_scale_identity
    (S : Finset ι) (x y : ι → E) (s : ℝ)
    (hpos : 0 < ∑ i ∈ S, ‖x i‖ ^ 2) :
    let s_star := (∑ i ∈ S, inner ℝ (x i) (y i)) / (∑ i ∈ S, ‖x i‖ ^ 2)
    ∑ i ∈ S, ‖s • x i - y i‖ ^ 2 =
      (∑ i ∈ S, ‖x i‖ ^ 2) * (s - s_star) ^ 2 + ∑ i ∈ S, ‖s_star • x i - y i‖ ^ 2 := by
  intro s_star
  have hne : (∑ i ∈ S, ‖x i‖ ^ 2) ≠ 0 := ne_of_gt hpos
  have hexp : ∀ t : ℝ, ∑ i ∈ S, ‖t • x i - y i‖ ^ 2 =
      t ^ 2 * (∑ i ∈ S, ‖x i‖ ^ 2) - 2 * t * (∑ i ∈ S, inner ℝ (x i) (y i)) + ∑ i ∈ S, ‖y i‖ ^ 2 := by
    intro t
    have hpt : ∀ i, ‖t • x i - y i‖ ^ 2 =
        t ^ 2 * ‖x i‖ ^ 2 - 2 * t * inner ℝ (x i) (y i) + ‖y i‖ ^ 2 := by
      intro i
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left]
      simp
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp s, hexp s_star]
  have hmul : s_star * (∑ i ∈ S, ‖x i‖ ^ 2) = ∑ i ∈ S, inner ℝ (x i) (y i) :=
    div_mul_cancel₀ _ hne
  rw [← hmul]
  ring

/-- **Closed-Form Optimal Scale Minimizes Squared Alignment Error.**
For every scalar `s : ℝ`, `s* = (∑ ⟪x_i, y_i⟫) / (∑ ‖x_i‖²)` globally minimizes
`∑ ‖s • x_i - y_i‖²`. -/
theorem optimal_scale_minimizes_sqError
    (S : Finset ι) (x y : ι → E) (s : ℝ)
    (hpos : 0 < ∑ i ∈ S, ‖x i‖ ^ 2) :
    let s_star := (∑ i ∈ S, inner ℝ (x i) (y i)) / (∑ i ∈ S, ‖x i‖ ^ 2)
    ∑ i ∈ S, ‖s_star • x i - y i‖ ^ 2 ≤ ∑ i ∈ S, ‖s • x i - y i‖ ^ 2 := by
  intro s_star
  rw [sqError_scale_identity S x y s hpos]
  have hnonneg : 0 ≤ (∑ i ∈ S, ‖x i‖ ^ 2) * (s - s_star) ^ 2 :=
    mul_nonneg (le_of_lt hpos) (sq_nonneg _)
  linarith

/-- **Strict Optimality of the Closed-Form Scalar Scale.**
For every scalar `s ≠ s*`, the optimal scale `s* = (∑ ⟪x_i, y_i⟫) / (∑ ‖x_i‖²)` yields a
STRICTLY smaller squared alignment error than `s`. -/
theorem optimal_scale_strictly_minimizes_sqError
    (S : Finset ι) (x y : ι → E) (s : ℝ)
    (hpos : 0 < ∑ i ∈ S, ‖x i‖ ^ 2)
    (hne : s ≠ (∑ i ∈ S, inner ℝ (x i) (y i)) / (∑ i ∈ S, ‖x i‖ ^ 2)) :
    let s_star := (∑ i ∈ S, inner ℝ (x i) (y i)) / (∑ i ∈ S, ‖x i‖ ^ 2)
    ∑ i ∈ S, ‖s_star • x i - y i‖ ^ 2 < ∑ i ∈ S, ‖s • x i - y i‖ ^ 2 := by
  intro s_star
  rw [sqError_scale_identity S x y s hpos]
  have hsub : s - s_star ≠ 0 := sub_ne_zero.mpr hne
  have hstrict : 0 < (∑ i ∈ S, ‖x i‖ ^ 2) * (s - s_star) ^ 2 :=
    mul_pos hpos (sq_pos_of_ne_zero hsub)
  linarith

/-- **Uniqueness of the Optimal Least-Squares Scalar.**
`s` attains the minimum squared error `∑ ‖s* • x_i - y_i‖²` IF AND ONLY IF `s = s*`. -/
theorem optimal_scale_unique
    (S : Finset ι) (x y : ι → E) (s : ℝ)
    (hpos : 0 < ∑ i ∈ S, ‖x i‖ ^ 2) :
    let s_star := (∑ i ∈ S, inner ℝ (x i) (y i)) / (∑ i ∈ S, ‖x i‖ ^ 2)
    (∑ i ∈ S, ‖s • x i - y i‖ ^ 2 = ∑ i ∈ S, ‖s_star • x i - y i‖ ^ 2) ↔ s = s_star := by
  intro s_star
  constructor
  · intro heq
    by_contra hne
    have hlt := optimal_scale_strictly_minimizes_sqError S x y s hpos hne
    dsimp only at hlt
    linarith
  · intro hs
    rw [hs]

/-- **Mapped-Norm vs. Unprojected-Norm Scale Suboptimality (Linear Map / Partial Isometry).**
Let `R : E →ₗ[ℝ] F` be any linear map (for instance, a rank-truncated partial isometry)
between inner-product spaces, and `a : ι → E`, `b : ι → F`. Whenever `R` strictly loses
energy (`0 < ∑ ‖R (a i)‖² < ∑ ‖a i‖²`) and the mapped cross-correlation is nonzero
(`∑ ⟪R (a i), b i⟫ ≠ 0`), using the mapped-norm optimal scalar
`s_mapped = (∑ ⟪R (a i), b i⟫) / (∑ ‖R (a i)‖²)` STRICTLY lowers squared alignment error
compared to the naive unprojected-norm scalar `s_unproj = (∑ ⟪R (a i), b i⟫) / (∑ ‖a i‖²)`. -/
theorem mapped_scale_strictly_beats_unprojected_norm_scale
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (S : Finset ι) (R : E →ₗ[ℝ] F) (a : ι → E) (b : ι → F)
    (hpos : 0 < ∑ i ∈ S, ‖R (a i)‖ ^ 2)
    (hdrop : ∑ i ∈ S, ‖R (a i)‖ ^ 2 < ∑ i ∈ S, ‖a i‖ ^ 2)
    (hcross : ∑ i ∈ S, inner ℝ (R (a i)) (b i) ≠ 0) :
    let s_mapped := (∑ i ∈ S, inner ℝ (R (a i)) (b i)) / (∑ i ∈ S, ‖R (a i)‖ ^ 2)
    let s_unproj := (∑ i ∈ S, inner ℝ (R (a i)) (b i)) / (∑ i ∈ S, ‖a i‖ ^ 2)
    ∑ i ∈ S, ‖s_mapped • R (a i) - b i‖ ^ 2 < ∑ i ∈ S, ‖s_unproj • R (a i) - b i‖ ^ 2 := by
  intro s_mapped s_unproj
  have hne : s_unproj ≠ s_mapped := by
    intro heq
    have h1 : (∑ i ∈ S, ‖R (a i)‖ ^ 2) ≠ 0 := ne_of_gt hpos
    have h2 : (∑ i ∈ S, ‖a i‖ ^ 2) ≠ 0 := ne_of_gt (lt_trans hpos hdrop)
    have hmul : (∑ i ∈ S, inner ℝ (R (a i)) (b i)) * (∑ i ∈ S, ‖R (a i)‖ ^ 2) =
        (∑ i ∈ S, inner ℝ (R (a i)) (b i)) * (∑ i ∈ S, ‖a i‖ ^ 2) := by
      have hdiv := (div_eq_div_iff h2 h1).mp heq
      linarith
    have hnorm_eq := mul_left_cancel₀ hcross hmul
    linarith
  exact optimal_scale_strictly_minimizes_sqError S (fun i => R (a i)) b s_unproj hpos hne

/-- **Exact Frobenius Energy-Matching Scale.**
Setting `s_F = √((∑ ‖y_i‖²) / (∑ ‖x_i‖²))` matches total squared Frobenius energy
`∑ ‖s_F • x_i‖² = ∑ ‖y_i‖²` identically. -/
theorem frobenius_scale_matches_energy
    (S : Finset ι) (x y : ι → E)
    (hx : 0 < ∑ i ∈ S, ‖x i‖ ^ 2) :
    let s_F := Real.sqrt ((∑ i ∈ S, ‖y i‖ ^ 2) / (∑ i ∈ S, ‖x i‖ ^ 2))
    ∑ i ∈ S, ‖s_F • x i‖ ^ 2 = ∑ i ∈ S, ‖y i‖ ^ 2 := by
  intro s_F
  have hy_nonneg : 0 ≤ ∑ i ∈ S, ‖y i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdiv_nonneg : 0 ≤ (∑ i ∈ S, ‖y i‖ ^ 2) / (∑ i ∈ S, ‖x i‖ ^ 2) :=
    div_nonneg hy_nonneg (le_of_lt hx)
  have hpt : ∀ i, ‖s_F • x i‖ ^ 2 = s_F ^ 2 * ‖x i‖ ^ 2 := by
    intro i
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hpt, ← Finset.mul_sum]
  dsimp only [s_F]
  rw [Real.sq_sqrt hdiv_nonneg, div_mul_cancel₀ _ (ne_of_gt hx)]

/-- **Cauchy–Schwarz Bridge Between Optimal Scale and Energy-Matching Scale (`|s*| ≤ s_F`).**
The least-squares scale `s* = (∑ ⟪x_i, y_i⟫) / (∑ ‖x_i‖²)` never exceeds the Frobenius
energy-matching scale `s_F = √((∑ ‖y_i‖²) / (∑ ‖x_i‖²))` in magnitude. -/
theorem abs_optimal_scale_le_frobenius_scale
    (S : Finset ι) (x y : ι → E)
    (hx : 0 < ∑ i ∈ S, ‖x i‖ ^ 2) :
    |(∑ i ∈ S, inner ℝ (x i) (y i)) / (∑ i ∈ S, ‖x i‖ ^ 2)| ≤
      Real.sqrt ((∑ i ∈ S, ‖y i‖ ^ 2) / (∑ i ∈ S, ‖x i‖ ^ 2)) := by
  have hy_nonneg : 0 ≤ ∑ i ∈ S, ‖y i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs_sq : (∑ i ∈ S, inner ℝ (x i) (y i)) ^ 2 ≤
      (∑ i ∈ S, ‖x i‖ ^ 2) * (∑ i ∈ S, ‖y i‖ ^ 2) := by
    have h1 : |∑ i ∈ S, inner ℝ (x i) (y i)| ≤ ∑ i ∈ S, ‖x i‖ * ‖y i‖ := by
      calc |∑ i ∈ S, inner ℝ (x i) (y i)|
          ≤ ∑ i ∈ S, |inner ℝ (x i) (y i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ S, ‖x i‖ * ‖y i‖ :=
          Finset.sum_le_sum fun i _ => abs_real_inner_le_norm (x i) (y i)
    have h2 : (∑ i ∈ S, ‖x i‖ * ‖y i‖) ^ 2 ≤ (∑ i ∈ S, ‖x i‖ ^ 2) * (∑ i ∈ S, ‖y i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖x i‖) (fun i => ‖y i‖)
    have hnn : 0 ≤ ∑ i ∈ S, ‖x i‖ * ‖y i‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [sq_abs (∑ i ∈ S, inner ℝ (x i) (y i)), abs_nonneg (∑ i ∈ S, inner ℝ (x i) (y i))]
  have hsq : ((∑ i ∈ S, inner ℝ (x i) (y i)) / (∑ i ∈ S, ‖x i‖ ^ 2)) ^ 2 ≤
      (∑ i ∈ S, ‖y i‖ ^ 2) / (∑ i ∈ S, ‖x i‖ ^ 2) := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hx) hx]
    nlinarith
  calc |(∑ i ∈ S, inner ℝ (x i) (y i)) / (∑ i ∈ S, ‖x i‖ ^ 2)|
      = Real.sqrt (((∑ i ∈ S, inner ℝ (x i) (y i)) / (∑ i ∈ S, ‖x i‖ ^ 2)) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ i ∈ S, ‖y i‖ ^ 2) / (∑ i ∈ S, ‖x i‖ ^ 2)) :=
        Real.sqrt_le_sqrt hsq

/-- **General Pythagorean `1 / M²` Averaging Identity for Pairwise-Orthogonal Perturbations.**
Suppose `M ≥ 1` vectors `c + e i` have pairwise-orthogonal perturbations `e : Fin M → E`
(`∀ i ≠ j, ⟪e i, e j⟫ = 0`, arbitrary possibly unequal norms). Then the unweighted average
`c_hat = (1 / M) • ∑ i, (c + e i)` satisfies
  `‖c_hat - c‖² = (∑ i, ‖e i‖²) / M²`. -/
theorem centroid_orthogonal_noise_general
    {M : ℕ} (hM : 0 < M) (c : E) (e : Fin M → E)
    (horth : ∀ i j : Fin M, i ≠ j → inner ℝ (e i) (e j) = 0) :
    ‖((1 / (M : ℝ)) • ∑ i : Fin M, (c + e i)) - c‖ ^ 2 =
      (∑ i : Fin M, ‖e i‖ ^ 2) / (M : ℝ) ^ 2 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have hdiff : ((1 / (M : ℝ)) • ∑ i : Fin M, (c + e i)) - c =
      (1 / (M : ℝ)) • ∑ i : Fin M, e i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, one_div_mul_cancel hM_ne, one_smul,
        add_sub_cancel_left]
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsum_sq : ‖∑ i : Fin M, e i‖ ^ 2 = ∑ i : Fin M, ‖e i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq (e i)
    · intro j _ hji
      exact horth i j hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum_sq]
  field_simp [hM_ne]

/-- **Equal-Norm Pythagorean `1 / M` Averaging Identity.**
Specialization of `centroid_orthogonal_noise_general` when every perturbation has equal
squared norm `‖e i‖² = σ²`: `‖c_hat - c‖² = σ² / M`.
(Note: for `σ² > 0`, `M` pairwise-orthogonal vectors exist only when `Module.rank ℝ E ≥ M`;
see `centroid_orthogonal_noise_witness` for an explicit non-vacuity witness in `ℝ^M`;
legacy identifier `_contraction` retained for compatibility.) -/
theorem centroid_orthogonal_noise_contraction
    {M : ℕ} (hM : 0 < M) (c : E) (e : Fin M → E) (σsq : ℝ)
    (horth : ∀ i j : Fin M, i ≠ j → inner ℝ (e i) (e j) = 0)
    (hnorm : ∀ i : Fin M, ‖e i‖ ^ 2 = σsq) :
    ‖((1 / (M : ℝ)) • ∑ i : Fin M, (c + e i)) - c‖ ^ 2 = σsq / (M : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  rw [centroid_orthogonal_noise_general hM c e horth]
  simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM_ne]

/-- For `M ≥ 2` and positive squared norm `σ² > 0`, the unweighted average of `M`
pairwise-orthogonal perturbations has strictly smaller squared error than each individual
term `σ²`. (Note: hypotheses require `Module.rank ℝ E ≥ M` and are vacuous otherwise.) -/
theorem centroid_strictly_beats_single_donor
    {M : ℕ} (hM : 2 ≤ M) (c : E) (e : Fin M → E) (σsq : ℝ)
    (hσ : 0 < σsq)
    (horth : ∀ i j : Fin M, i ≠ j → inner ℝ (e i) (e j) = 0)
    (hnorm : ∀ i : Fin M, ‖e i‖ ^ 2 = σsq) :
    ‖((1 / (M : ℝ)) • ∑ i : Fin M, (c + e i)) - c‖ ^ 2 < σsq := by
  have hMpos : 0 < M := by omega
  rw [centroid_orthogonal_noise_contraction hMpos c e σsq horth hnorm]
  have hMgt : (1 : ℝ) < (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- **Non-Vacuity Witness in `EuclideanSpace ℝ (Fin M)`.**
For every `M ≥ 1` and `σ > 0`, the scaled standard basis vectors `e i = PiLp.single 2 i σ`
in `ℝ^M` satisfy pairwise orthogonality, equal squared norm `σ²`, exact centroid error
`σ² / M`, and strictly lower error than `σ²` whenever `M ≥ 2`. -/
theorem centroid_orthogonal_noise_witness
    {M : ℕ} (hM : 0 < M) (c : EuclideanSpace ℝ (Fin M)) {σ : ℝ} (hσ : 0 < σ) :
    let e : Fin M → EuclideanSpace ℝ (Fin M) := fun i => PiLp.single 2 i σ
    (∀ i j : Fin M, i ≠ j → inner ℝ (e i) (e j) = 0) ∧
    (∀ i : Fin M, ‖e i‖ ^ 2 = σ ^ 2) ∧
    ‖((1 / (M : ℝ)) • ∑ i : Fin M, (c + e i)) - c‖ ^ 2 = σ ^ 2 / (M : ℝ) ∧
    (2 ≤ M → ‖((1 / (M : ℝ)) • ∑ i : Fin M, (c + e i)) - c‖ ^ 2 < σ ^ 2) := by
  intro e
  have horth : ∀ i j : Fin M, i ≠ j → inner ℝ (e i) (e j) = 0 := by
    intro i j hij
    dsimp only [e]
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [PiLp.single_apply, RCLike.inner_apply, conj_trivial]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]
  have hnorm : ∀ i : Fin M, ‖e i‖ ^ 2 = σ ^ 2 := by
    intro i
    dsimp only [e]
    rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  refine ⟨horth, hnorm,
    centroid_orthogonal_noise_contraction hM c e (σ ^ 2) horth hnorm,
    fun h2 => centroid_strictly_beats_single_donor h2 c e (σ ^ 2) (sq_pos_of_pos hσ) horth hnorm⟩

end ScaleAndCentroid

/-! ## Registered Foundation Nodes -/

section RegisteredNodes

def node_gram_invariant_of_linearIsometryEquiv : Foundation.Meta.NodeMeta :=
  { decl := ``gram_invariant_of_linearIsometryEquiv,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "GRAM-MATRIX INVARIANCE: every linear isometry equivalence R : E ≃ₗᵢ[ℝ] F preserves all pairwise inner products",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_dist_invariant_of_linearIsometryEquiv : Foundation.Meta.NodeMeta :=
  { decl := ``dist_invariant_of_linearIsometryEquiv,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "DISTANCE INVARIANCE: every linear isometry equivalence R : E ≃ₗᵢ[ℝ] F preserves all pairwise Euclidean distances",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_platonic_rotation_exists_on_span : Foundation.Meta.NodeMeta :=
  { decl := ``platonic_rotation_exists_on_span,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "GRAM-MATRIX RIGIDITY (EXISTENCE): equal pairwise Gram matrices imply existence of a linear isometry equivalence between spans mapping a_i ↦ b_i",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_platonic_rotation_unique_on_span : Foundation.Meta.NodeMeta :=
  { decl := ``platonic_rotation_unique_on_span,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "UNIQUENESS OF SPAN LINEAR ISOMETRY: any two linear isometry equivalences between spans agreeing on all generators a_i are equal",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_platonic_isometry_existsUnique_iff_gram_eq : Foundation.Meta.NodeMeta :=
  { decl := ``platonic_isometry_existsUnique_iff_gram_eq,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "GRAM-MATRIX RIGIDITY IFF (∃!): pairwise Gram equality holds iff there exists a unique linear isometry equivalence span(range a) ≃ₗᵢ[ℝ] span(range b) mapping a_i ↦ b_i",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_isOrthogonal_iff_transpose_mul_self : Foundation.Meta.NodeMeta :=
  { decl := ``isOrthogonal_iff_transpose_mul_self,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FINITE ORTHOGONALITY ONE-SIDED IFF: on Fin d, IsOrthogonal Q ↔ Qᵀ * Q = 1",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_isOrthogonal_iff_mem_orthogonalGroup : Foundation.Meta.NodeMeta :=
  { decl := ``isOrthogonal_iff_mem_orthogonalGroup,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "ORTHOGONAL GROUP BRIDGE: IsOrthogonal Q ↔ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_frobSq_sub_eq_add_sub_two_trace : Foundation.Meta.NodeMeta :=
  { decl := ``frobSq_sub_eq_add_sub_two_trace,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FROBENIUS–TRACE EXPANSION: for Q ∈ O(d), ‖A Qᵀ - B‖_F² = ‖A‖_F² + ‖B‖_F² - 2 tr(Qᵀ Bᵀ A)",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_orthogonal_diag_le_one : Foundation.Meta.NodeMeta :=
  { decl := ``orthogonal_diag_le_one,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "ORTHOGONAL DIAGONAL BOUND: for W * Wᵀ = 1, every diagonal entry satisfies W k k ≤ 1",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_trace_mul_svd_le_sum_sv : Foundation.Meta.NodeMeta :=
  { decl := ``trace_mul_svd_le_sum_sv,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "SVD ORTHOGONAL TRACE BOUND: for U, V, Q ∈ O(d) and σ ≥ 0, tr(Qᵀ U diag(σ) Vᵀ) ≤ ∑ σ_k",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_exists_real_svd : Foundation.Meta.NodeMeta :=
  { decl := ``exists_real_svd,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "REAL SQUARE SVD EXISTENCE: every d × d real matrix admits M = U diag(σ) Vᵀ with U, V ∈ O(d) and σ ≥ 0",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_orthogonal_procrustes_optimal : Foundation.Meta.NodeMeta :=
  { decl := ``orthogonal_procrustes_optimal,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "ORTHOGONAL PROCRUSTES GLOBAL OPTIMALITY (SVD FORM): for BᵀA = U diag(σ) Vᵀ with σ ≥ 0, Q⋆ = UVᵀ ∈ O(d) globally minimizes ‖AQᵀ - B‖_F² over all Q ∈ O(d)",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_exists_orthogonal_procrustes_minimizer : Foundation.Meta.NodeMeta :=
  { decl := ``exists_orthogonal_procrustes_minimizer,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "UNCONDITIONAL ORTHOGONAL PROCRUSTES MINIMIZER EXISTENCE: for any A, B ∈ ℝ^(n×d), there exists Q⋆ ∈ O(d) globally minimizing ‖AQᵀ - B‖_F² over O(d)",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_sqError_scale_identity : Foundation.Meta.NodeMeta :=
  { decl := ``sqError_scale_identity,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "COMPLETING-THE-SQUARE SCALAR SCALING IDENTITY: for ∑‖x_i‖² > 0, ∑‖s x_i - y_i‖² = (∑‖x_i‖²)(s - s*)² + ∑‖s* x_i - y_i‖²",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_optimal_scale_minimizes_sqError : Foundation.Meta.NodeMeta :=
  { decl := ``optimal_scale_minimizes_sqError,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "GLOBAL SCALAR LEAST-SQUARES OPTIMALITY: for ∑‖x_i‖² > 0, s* = (∑⟪x_i, y_i⟫) / (∑‖x_i‖²) globally minimizes ∑‖s x_i - y_i‖²",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_optimal_scale_strictly_minimizes_sqError : Foundation.Meta.NodeMeta :=
  { decl := ``optimal_scale_strictly_minimizes_sqError,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "STRICT OPTIMALITY OF LEAST-SQUARES SCALE: for ∑‖x_i‖² > 0 and s ≠ s*, ∑‖s* x_i - y_i‖² < ∑‖s x_i - y_i‖²",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_optimal_scale_unique : Foundation.Meta.NodeMeta :=
  { decl := ``optimal_scale_unique,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "UNIQUENESS OF LEAST-SQUARES SCALE: for ∑‖x_i‖² > 0, ∑‖s x_i - y_i‖² = ∑‖s* x_i - y_i‖² iff s = s*",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_mapped_scale_strictly_beats_unprojected_norm_scale : Foundation.Meta.NodeMeta :=
  { decl := ``mapped_scale_strictly_beats_unprojected_norm_scale,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "MAPPED-NORM SCALE SUBOPTIMALITY: when linear R strictly contracts ∑‖R a_i‖² < ∑‖a_i‖² with nonzero cross-term, mapped-norm scale strictly beats unprojected-norm scale",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_frobenius_scale_matches_energy : Foundation.Meta.NodeMeta :=
  { decl := ``frobenius_scale_matches_energy,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FROBENIUS ENERGY-MATCHING SCALE: for ∑‖x_i‖² > 0, s_F = √(∑‖y_i‖² / ∑‖x_i‖²) satisfies ∑‖s_F x_i‖² = ∑‖y_i‖²",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_abs_optimal_scale_le_frobenius_scale : Foundation.Meta.NodeMeta :=
  { decl := ``abs_optimal_scale_le_frobenius_scale,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "CAUCHY–SCHWARZ SCALE BOUND: for ∑‖x_i‖² > 0, least-squares scale satisfies |s*| ≤ s_F",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_centroid_orthogonal_noise_general : Foundation.Meta.NodeMeta :=
  { decl := ``centroid_orthogonal_noise_general,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "PYTHAGOREAN 1/M² AVERAGING IDENTITY (GENERAL NORMS): for M > 0 pairwise-orthogonal perturbations e_m, ‖(1/M)∑(c + e_m) - c‖² = (∑‖e_m‖²) / M²",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_centroid_orthogonal_noise_contraction : Foundation.Meta.NodeMeta :=
  { decl := ``centroid_orthogonal_noise_contraction,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "PYTHAGOREAN 1/M AVERAGING IDENTITY (EQUAL NORMS): for M > 0 pairwise-orthogonal perturbations of squared norm σ², ‖(1/M)∑(c + e_m) - c‖² = σ² / M",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_centroid_strictly_beats_single_donor : Foundation.Meta.NodeMeta :=
  { decl := ``centroid_strictly_beats_single_donor,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "STRICT 1/M AVERAGING IMPROVEMENT: for M ≥ 2 pairwise-orthogonal perturbations of squared norm σ² > 0, the average has squared error strictly less than σ²",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

def node_centroid_orthogonal_noise_witness : Foundation.Meta.NodeMeta :=
  { decl := ``centroid_orthogonal_noise_witness,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "NON-VACUITY WITNESS FOR ORTHOGONAL PERTURBATION AVERAGING: scaled basis vectors in ℝ^M witness pairwise orthogonality, error σ²/M, and strict improvement for M ≥ 2",
    paper := "Platonic Centroid Lean Formalization 2026-11-26" }

end RegisteredNodes

end Foundation.Rung0.PlatonicProcrustes

#print axioms Foundation.Rung0.PlatonicProcrustes.gram_invariant_of_linearIsometryEquiv
#print axioms Foundation.Rung0.PlatonicProcrustes.dist_invariant_of_linearIsometryEquiv
#print axioms Foundation.Rung0.PlatonicProcrustes.platonic_rotation_exists_on_span
#print axioms Foundation.Rung0.PlatonicProcrustes.platonic_rotation_unique_on_span
#print axioms Foundation.Rung0.PlatonicProcrustes.platonic_isometry_existsUnique_iff_gram_eq
#print axioms Foundation.Rung0.PlatonicProcrustes.isOrthogonal_iff_transpose_mul_self
#print axioms Foundation.Rung0.PlatonicProcrustes.isOrthogonal_iff_mem_orthogonalGroup
#print axioms Foundation.Rung0.PlatonicProcrustes.frobSq_sub_eq_add_sub_two_trace
#print axioms Foundation.Rung0.PlatonicProcrustes.orthogonal_diag_le_one
#print axioms Foundation.Rung0.PlatonicProcrustes.trace_mul_svd_le_sum_sv
#print axioms Foundation.Rung0.PlatonicProcrustes.exists_real_svd
#print axioms Foundation.Rung0.PlatonicProcrustes.orthogonal_procrustes_optimal
#print axioms Foundation.Rung0.PlatonicProcrustes.exists_orthogonal_procrustes_minimizer
#print axioms Foundation.Rung0.PlatonicProcrustes.sqError_scale_identity
#print axioms Foundation.Rung0.PlatonicProcrustes.optimal_scale_minimizes_sqError
#print axioms Foundation.Rung0.PlatonicProcrustes.optimal_scale_strictly_minimizes_sqError
#print axioms Foundation.Rung0.PlatonicProcrustes.optimal_scale_unique
#print axioms Foundation.Rung0.PlatonicProcrustes.mapped_scale_strictly_beats_unprojected_norm_scale
#print axioms Foundation.Rung0.PlatonicProcrustes.frobenius_scale_matches_energy
#print axioms Foundation.Rung0.PlatonicProcrustes.abs_optimal_scale_le_frobenius_scale
#print axioms Foundation.Rung0.PlatonicProcrustes.centroid_orthogonal_noise_general
#print axioms Foundation.Rung0.PlatonicProcrustes.centroid_orthogonal_noise_contraction
#print axioms Foundation.Rung0.PlatonicProcrustes.centroid_strictly_beats_single_donor
#print axioms Foundation.Rung0.PlatonicProcrustes.centroid_orthogonal_noise_witness
