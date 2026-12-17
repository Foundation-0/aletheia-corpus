/- Reading edition
Relates the rational symplectic Lie algebra to the infinitesimally symplectic condition,
showing closure under ring maps, differences and commutators, then assembles these facts
into the period Lie algebra statement.
-/

import Mathlib
import P.Siegel.T.ThetaUniformizationAssembly
set_option autoImplicit false

noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma mem_sp_iff_isInfSymplectic (A : MatrixFamily g ℚ) : A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ ↔ IsInfinitesimallySymplectic A := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, IsInfinitesimallySymplectic, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

private lemma isInfSymplectic_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : MatrixFamily g R}
    (h : IsInfinitesimallySymplectic a) : IsInfinitesimallySymplectic (a.map f) := by
  have hIndexJ : (Matrix.J (Fin g) R).map f = Matrix.J (Fin g) S := by
    simp [Matrix.J, Matrix.fromBlocks_map, Matrix.map_neg, Matrix.map_one]
  unfold IsInfinitesimallySymplectic at h ⊢
  rw [← hIndexJ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add f), h,
    Matrix.map_zero _ (map_zero f)]

private lemma isInfSymplectic_sub {R : Type} [CommRing R] {a b : MatrixFamily g R} (ha : IsInfinitesimallySymplectic a) (hb : IsInfinitesimallySymplectic b) :
    IsInfinitesimallySymplectic (a - b) := by
  unfold IsInfinitesimallySymplectic at ha hb ⊢
  rw [transpose_sub, sub_mul, Matrix.mul_sub, sub_add_sub_comm, ha, hb, sub_zero]

private lemma isInfSymplectic_commutator {R : Type} [CommRing R] {a b : MatrixFamily g R} (ha : IsInfinitesimallySymplectic a) (hb : IsInfinitesimallySymplectic b) :
    IsInfinitesimallySymplectic (a * b - b * a) := by
  unfold IsInfinitesimallySymplectic at ha hb ⊢
  have ha' : aᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have hb' : bᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * b) := eq_neg_of_add_eq_zero_left hb
  rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ha', hb']
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hb', ha', Matrix.neg_mul, neg_neg, Matrix.mul_sub]
  abel

private lemma isSymplectic_of_mem_span {a : MatrixFamily g ℝ} (h : a ∈ project2 (LieAlgebra.Symplectic.sp (Fin g) ℚ)) :
    IsInfinitesimallySymplectic a := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact isInfSymplectic_map (Rat.castHom ℝ) ((mem_sp_iff_isInfSymplectic A).1 hA)
  | zero => simp [IsInfinitesimallySymplectic]
  | add x y _ _ hx hy =>
    unfold IsInfinitesimallySymplectic at hx hy ⊢
    rw [transpose_add, add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold IsInfinitesimallySymplectic at hx ⊢
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma mem_realSpan_sp_of_isInfSymplectic (hMatrixInput4 : RealSpanRationalCriterion) (hMatrixAux3 : MultiplicityBound) {a : MatrixFamily g ℝ} (h : IsInfinitesimallySymplectic a) :
    a ∈ project2 (LieAlgebra.Symplectic.sp (Fin g) ℚ) :=
  (hMatrixInput4 g _ a).2 fun l => Submodule.subset_span ((mem_sp_iff_isInfSymplectic _).2 ((hMatrixAux3 g ⊥ a l).2 h))

private lemma ev_isSymm_of_isInfSymplectic {τ : CoordinateFamily g} (hτ : τ.IsSymm) {a : MatrixFamily g ℂ} (ha : IsInfinitesimallySymplectic a) : (ev τ a).IsSymm := by
  have hP : fromCols (1 : CoordinateFamily g) (-τ) = (fromRows τ (1 : CoordinateFamily g))ᵀ * Matrix.J (Fin g) ℂ := by
    rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, hτ]
    simp
  have ha' : aᵀ * Matrix.J (Fin g) ℂ = -(Matrix.J (Fin g) ℂ * a) := eq_neg_of_add_eq_zero_left ha
  unfold ev Matrix.IsSymm
  rw [hP, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc aᵀ, ha']
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

private lemma sym_of_upperTriangle {M : CoordinateFamily g} (hM : M.IsSymm) : sym (upperTriangularCoords M) = M := by
  ext i j
  simp only [sym, upperTriangularCoords, of_apply]
  split_ifs
  · rfl
  · exact hM.apply i j

private def symLinearMap2 (g : ℕ) : Point3 g →ₗ[ℂ] CoordinateFamily g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c v := by ext i j; simp only [sym, of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

theorem period_lie_algebra_from_inputs : PeriodLieAlgebraFromInputs := by
  intro hFirstCond _ hMatrixInput4 hMatrixAux3 hTauCond g τ hτ
  have hIndexJ : ∀ τ' ∈ siegelProof g, IsInfinitesimallySymplectic (hcLe2 τ') := fun τ' h => (hFirstCond g τ' h).2.1.2.1
  refine ⟨LieAlgebra.Symplectic.sp (Fin g) ℚ, ⟨hτ, fun A hA => (mem_sp_iff_isInfSymplectic A).1 hA, fun A hA => ?_⟩,
    ?_, ?_⟩
  · exact mem_realSpan_sp_of_isInfSymplectic hMatrixInput4 hMatrixAux3 (isInfSymplectic_commutator (hIndexJ τ hτ) (isInfSymplectic_map (Rat.castHom ℝ) ((mem_sp_iff_isInfSymplectic A).1 hA)))
  · ext τ'
    exact ⟨fun h => h.1, fun h => ⟨h, mem_realSpan_sp_of_isInfSymplectic hMatrixInput4 hMatrixAux3 (isInfSymplectic_sub (hIndexJ τ' h) (hIndexJ τ hτ))⟩⟩
  · have hL : project2 (LieAlgebra.Symplectic.sp (Fin g) ℚ) ⊓ anticommutingSubmodule τ ≤ pp (evalSup τ) := fun a ha => by
      have h2 := ha.2
      simp only [anticommutingSubmodule, pp, LinearMap.mem_ker, LinearMap.add_apply] at h2 ⊢
      rw [add_comm]
      exact h2
    have hE := hTauCond g τ hτ _ (LinearMap.range (symLinearMap2 g)) hL fun a ha =>
      ⟨upperTriangularCoords (ev τ (a.map ofReal)), sym_of_upperTriangle (ev_isSymm_of_isInfSymplectic hτ.1
        (isInfSymplectic_map Complex.ofRealHom (isSymplectic_of_mem_span ha.1)))⟩
    have hr : Module.finrank ℂ (LinearMap.range (symLinearMap2 g)) ≤ Fintype.card (archimedeanSum g) :=
      (LinearMap.finrank_range_le _).trans (by simp)
    unfold hFinMod
    omega

end Siegel2.AnalyticUniformization
