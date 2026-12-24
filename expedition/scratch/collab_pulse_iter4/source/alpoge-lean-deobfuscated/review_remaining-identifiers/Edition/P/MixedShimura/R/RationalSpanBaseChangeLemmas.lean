/- Reading edition
Characterises scalar extensions of rational matrix subspaces through rational functionals,
computes their dimension, transfers membership between real and complex spans and records
bracket identities for a linear period evaluation.
-/

import P.MixedShimura.B.BlockParabolicLieAlgebra

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.FieldDegreeStatement
open Matrix Complex Siegel2 MixedShimura2.ParabolicLieAlgebraBounds Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {K : Type} [Field K] [CharZero K]

theorem mem_rationalSpan_iff_functionals {A : Matrix m n K} : A ∈ baseChangeSubmodule K U ↔ ∀ φ : K →ₗ[ℚ] ℚ, A.map φ ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      intro φ
      convert U.smul_mem (φ 1) hB using 1
      ext i j
      simpa [mul_comm] using φ.map_smul (B i j) 1
    | zero => intro φ; simp
    | add x y _ _ a b => intro φ; rw [Matrix.map_add _ (map_add φ)]; exact U.add_mem (a φ) (b φ)
    | smul t x _ a => exact fun φ => a (φ ∘ₗ LinearMap.mulLeft ℚ t)
  · let b := Basis.ofVectorSpace ℚ K
    have e : A = ∑ k ∈ Finset.univ.biUnion fun p : m × n => (b.repr (A p.1 p.2)).support,
        b k • (A.map (b.coord k)).map Rat.cast := by
      ext i j
      refine (b.linearCombination_repr (A i j)).symm.trans ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (A p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp), Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [Rat.smul_def, mul_comm]
    exact e ▸ sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

theorem finrank_rationalSpan_eq : finrank K (baseChangeSubmodule K U) = finrank ℚ U := by
  let b := finBasis ℚ U
  have e : baseChangeSubmodule K U = Submodule.span K (Set.range fun i => (b i).1.map (Rat.cast : ℚ → K)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, (b i).2, rfl⟩))
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : _ → ℚ, ∑ i, t i • b i = ⟨A, hA⟩ := ⟨_, b.sum_repr _⟩
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun i => t i, ?_⟩
    ext i j
    simpa [Matrix.sum_apply] using congrArg (fun x : U => ((x.1 i j : ℚ) : K)) ht
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  refine Fintype.linearIndependent_iff.2 fun t ht k => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
    Fintype.linearIndependent_iff.1 b.linearIndependent (fun k => φ (t k)) (Subtype.ext ?_) k
  ext i j
  have := congrArg φ (congrFun (congrFun ht i) j)
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm (t _), ← Rat.smul_def, map_sum,
    map_smul] at this
  simpa [Matrix.sum_apply, mul_comm] using this

theorem of_real_matrix_mem_complex_span {x : Matrix m n ℝ} (h : x ∈ baseChangeSubmodule ℝ U) : local_rules x ∈ baseChangeSubmodule ℂ U :=
  mem_rationalSpan_iff_functionals.2 fun φ => mem_rationalSpan_iff_functionals.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)

theorem re_im_mem_real_span {X : Matrix m n ℂ} (h : X ∈ baseChangeSubmodule ℂ U) : X.map re ∈ baseChangeSubmodule ℝ U ∧ X.map im ∈ baseChangeSubmodule ℝ U :=
  ⟨mem_rationalSpan_iff_functionals.2 fun φ => mem_rationalSpan_iff_functionals.1 h (φ ∘ₗ reLm.restrictScalars ℚ), mem_rationalSpan_iff_functionals.2 fun φ => mem_rationalSpan_iff_functionals.1 h (φ ∘ₗ imLm.restrictScalars ℚ)⟩

theorem I_smul_sub_mem_complex_span_iff {x y : Matrix m n ℝ} : I • local_rules x - local_rules y ∈ baseChangeSubmodule ℂ U ↔ x ∈ baseChangeSubmodule ℝ U ∧ y ∈ baseChangeSubmodule ℝ U := by
  refine ⟨fun h => ⟨?_, neg_mem_iff.1 ?_⟩, fun h => sub_mem (Submodule.smul_mem _ _ (of_real_matrix_mem_complex_span h.1)) (of_real_matrix_mem_complex_span h.2)⟩
  · convert (re_im_mem_real_span h).2 using 1; ext; simp [local_rules]
  · convert (re_im_mem_real_span h).1 using 1; ext; simp [local_rules]

theorem of_real_matrix_mem_complex_span_iff {x : Matrix m n ℝ} : local_rules x ∈ baseChangeSubmodule ℂ U ↔ x ∈ baseChangeSubmodule ℝ U := ⟨fun h => (re_im_mem_real_span h).1, of_real_matrix_mem_complex_span⟩

omit [Fintype m] [Fintype n] [CharZero K] in
theorem map_mem_of_mem_rationalSpan {W : Type} [AddCommGroup W] [Module K W] (f : Matrix m n K →ₗ[K] W) {V : Submodule K W}
    (h : ∀ A ∈ U, f (A.map Rat.cast) ∈ V) {x : Matrix m n K} (hx : x ∈ baseChangeSubmodule K U) : f x ∈ V :=
  (Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) : _ ≤ V.comap f) hx
end

theorem map_lie_block_matrix {K K' : Type} [Field K] [Field K'] (f : K →+ K') (c : K) (a : MatrixFamily g K) (v : IsPowerProductForm g r K) (S : ReducedFourVertexData r K) :
    (toSubmodule2 c a v S).map f = toSubmodule2 (f c) (a.map f) (v.map f) (S.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e3 g r).surjective x
  obtain ⟨y, rfl⟩ := (e3 g r).surjective y
  rw [map_apply, toSubmodule2, toSubmodule2, blocks_reindex_apply, blocks_reindex_apply]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;>
    simp [J, mul_apply, one_apply, Fintype.sum_sum_type, apply_ite f]

theorem map_J3 {K K' : Type} [Field K] [Field K'] (f : K →+* K') : (J (Fin g) K).map f = J (Fin g) K' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem map_symplectic_bracket3 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (v w : IsPowerProductForm g r K) :
    (scaledBoxBudget v w).map f = scaledBoxBudget (v.map f) (w.map f) := by
  simp only [scaledBoxBudget, Matrix.map_sub _ (map_sub f), Matrix.map_mul, map_J3, transpose_map]

theorem map_infinitesimal_symplectic {K K' : Type} [Field K] [Field K'] (f : K →+* K') {a : MatrixFamily g K} (h : IsInfinitesimallySymplectic a) : IsInfinitesimallySymplectic (a.map f) := by
  have := congrArg (·.map f) h
  simpa only [IsInfinitesimallySymplectic, Matrix.map_add _ (map_add f), Matrix.map_mul, map_J3, transpose_map, Matrix.map_zero _ (map_zero f)] using this

theorem bracket_mul_eq_neg_bracket_mul {a : MatrixFamily g ℝ} (h : IsInfinitesimallySymplectic a) (v w : IsPowerProductForm g r ℝ) : scaledBoxBudget (a * v) w = -scaledBoxBudget v (a * w) := by
  have e : aᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * a) := eq_neg_of_add_eq_zero_left h
  simp only [scaledBoxBudget, transpose_mul, Matrix.mul_assoc _ aᵀ, e, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel

def infinitesimalAction2 (T : CoordinateFamily (g + r)) : MatrixFamily (g + r) ℂ →ₗ[ℂ] CoordinateFamily (g + r) where
  toFun A := periodGraphQuotient T * A * periodGraphInclusion T
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem evalLinear_bracket_graph {T : CoordinateFamily (g + r)} (hT : (periodBasisMatrix T).det ≠ 0) (A : MatrixFamily (g + r) ℂ) :
    infinitesimalAction2 T ⁅inducedMap T, A⁆ = -(2 * I) • infinitesimalAction2 T A ∧ (infinitesimalAction2 T A = 0 → ⁅inducedMap T, ⁅inducedMap T, A⁆⁆ = (2 * I) • ⁅inducedMap T, A⁆) := by
  have e : inducedMap T * periodBasisMatrix T = periodBasisMatrix T * fromBlocks (I • 1) 0 0 (-I • 1) := nonsing_inv_mul_cancel_right _ _ hT.isUnit
  have can : ∀ {k : Type} {X Y : Matrix k (SymplecticIndex (g + r)) ℂ}, X * periodBasisMatrix T = Y * periodBasisMatrix T → X = Y := fun {k X Y} h => by
    rw [← mul_nonsing_inv_cancel_right _ X hT.isUnit, h, mul_nonsing_inv_cancel_right _ _ hT.isUnit]
  obtain ⟨X, hX⟩ : ∃ X, periodBasisMatrix T = fromCols (periodGraphInclusion T) X := ⟨_, rfl⟩
  rw [hX] at e can
  simp only [mul_fromCols, fromCols_ext_iff] at can
  rw [mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at e
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at e
  have z : periodGraphQuotient T * periodGraphInclusion T = 0 := by simp [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows]
  have e1 : periodGraphQuotient T * inducedMap T = -I • periodGraphQuotient T := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, Matrix.smul_mul, z, smul_zero, and_self])
  generalize inducedMap T = G at e e1
  refine ⟨?_, fun h => can ?_⟩
  · show periodGraphQuotient T * (G * A - A * G) * periodGraphInclusion T = -(2 * I) • (periodGraphQuotient T * A * periodGraphInclusion T)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ G, e.1,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    congr 1
    ring
  have e2 : G * G = -1 := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, smul_smul]; simp)
  have e3 : G * (A * periodGraphInclusion T) = I • (A * periodGraphInclusion T) := by
    have h1 : periodGraphQuotient T * (A * periodGraphInclusion T) = 0 := (Matrix.mul_assoc _ _ _).symm.trans h
    rw [← fromRows_toRows (A * periodGraphInclusion T), periodGraphQuotient, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at h1
    have h2 : A * periodGraphInclusion T = periodGraphInclusion T * (A * periodGraphInclusion T).toRows₂ := by
      rw [periodGraphInclusion.eq_1 T, fromRows_mul, Matrix.one_mul, ← periodGraphInclusion.eq_1 T, ← h1, fromRows_toRows]
    rw [h2, ← Matrix.mul_assoc, e.1, Matrix.smul_mul]
  have hDoubleGMul : G * (G * (A * X)) = -(A * X) := by rw [← Matrix.mul_assoc, e2, Matrix.neg_mul, Matrix.one_mul]
  simp only [Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc, e.1, e.2,
    Matrix.mul_smul, e3, hDoubleGMul]
  clear * -
  constructor
  · simp
  · match_scalars
    · linear_combination -I_mul_I
    · ring

end MixedShimura2.FieldDegreeStatement
