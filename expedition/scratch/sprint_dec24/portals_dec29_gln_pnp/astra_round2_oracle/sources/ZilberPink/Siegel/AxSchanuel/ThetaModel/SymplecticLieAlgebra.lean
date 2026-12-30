import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma mem_sp_iff_isSymplecticLie (A : Mat g ℚ) : A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ ↔ IsSymplecticLie A := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, IsSymplecticLie, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

private lemma isSymplecticLie_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : Mat g R}
    (h : IsSymplecticLie a) : IsSymplecticLie (a.map f) := by
  have hJ : (Matrix.J (Fin g) R).map f = Matrix.J (Fin g) S := by
    simp [Matrix.J, Matrix.fromBlocks_map, Matrix.map_neg, Matrix.map_one]
  unfold IsSymplecticLie at h ⊢
  rw [← hJ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add f), h,
    Matrix.map_zero _ (map_zero f)]

private lemma isSymplecticLie_sub {R : Type} [CommRing R] {a b : Mat g R} (ha : IsSymplecticLie a) (hb : IsSymplecticLie b) :
    IsSymplecticLie (a - b) := by
  unfold IsSymplecticLie at ha hb ⊢
  rw [transpose_sub, sub_mul, Matrix.mul_sub, sub_add_sub_comm, ha, hb, sub_zero]

private lemma isSymplecticLie_commutator {R : Type} [CommRing R] {a b : Mat g R} (ha : IsSymplecticLie a) (hb : IsSymplecticLie b) :
    IsSymplecticLie (a * b - b * a) := by
  unfold IsSymplecticLie at ha hb ⊢
  have ha' : aᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have hb' : bᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * b) := eq_neg_of_add_eq_zero_left hb
  rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ha', hb']
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hb', ha', Matrix.neg_mul, neg_neg, Matrix.mul_sub]
  abel

private lemma isSymplecticLie_of_mem_rs {a : Mat g ℝ} (h : a ∈ rs (LieAlgebra.Symplectic.sp (Fin g) ℚ)) :
    IsSymplecticLie a := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact isSymplecticLie_map (Rat.castHom ℝ) ((mem_sp_iff_isSymplecticLie A).1 hA)
  | zero => simp [IsSymplecticLie]
  | add x y _ _ hx hy =>
    unfold IsSymplecticLie at hx hy ⊢
    rw [transpose_add, add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold IsSymplecticLie at hx ⊢
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma mem_realSpan_sp_of_isSymplecticLie (a1a : MemRealSpanIffRationalDuals) (a1b : A1b) {a : Mat g ℝ} (h : IsSymplecticLie a) :
    a ∈ rs (LieAlgebra.Symplectic.sp (Fin g) ℚ) :=
  (a1a g _ a).2 fun l => Submodule.subset_span ((mem_sp_iff_isSymplecticLie _).2 ((a1b g ⊥ a l).2 h))

private lemma ev_isSymm {τ : Pt g} (hτ : τ.IsSymm) {a : Mat g ℂ} (ha : IsSymplecticLie a) : (ev τ a).IsSymm := by
  have hP : fromCols (1 : Pt g) (-τ) = (fromRows τ (1 : Pt g))ᵀ * Matrix.J (Fin g) ℂ := by
    rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, hτ]
    simp
  have ha' : aᵀ * Matrix.J (Fin g) ℂ = -(Matrix.J (Fin g) ℂ * a) := eq_neg_of_add_eq_zero_left ha
  unfold ev Matrix.IsSymm
  rw [hP, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc aᵀ, ha']
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

private lemma sym_coords_of_isSymm {M : Pt g} (hM : M.IsSymm) : sym (upperTriangleCoords M) = M := by
  ext i j
  simp only [sym, upperTriangleCoords, of_apply]
  split_ifs
  · rfl
  · exact hM.apply i j

private def symLinearMap (g : ℕ) : SymmetricCoordinateSpace g →ₗ[ℂ] Pt g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c v := by ext i j; simp only [sym, of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

theorem fullSymplecticOfParts_holds : FullSymplecticOfParts := by
  intro j1 _ a1a a1b a4b g τ hτ
  have hJ : ∀ τ' ∈ siegel g, IsSymplecticLie (cx τ') := fun τ' h => (j1 g τ' h).2.1.2.1
  refine ⟨LieAlgebra.Symplectic.sp (Fin g) ℚ, ⟨hτ, fun A hA => (mem_sp_iff_isSymplecticLie A).1 hA, fun A hA => ?_⟩,
    ?_, ?_⟩
  · exact mem_realSpan_sp_of_isSymplecticLie a1a a1b (isSymplecticLie_commutator (hJ τ hτ) (isSymplecticLie_map (Rat.castHom ℝ) ((mem_sp_iff_isSymplecticLie A).1 hA)))
  · ext τ'
    exact ⟨fun h => h.1, fun h => ⟨h, mem_realSpan_sp_of_isSymplecticLie a1a a1b (isSymplecticLie_sub (hJ τ' h) (hJ τ hτ))⟩⟩
  · have hL : rs (LieAlgebra.Symplectic.sp (Fin g) ℚ) ⊓ anti τ ≤ pp (SiegelComplexStructure τ) := fun a ha => by
      have h2 := ha.2
      simp only [anti, pp, LinearMap.mem_ker, LinearMap.add_apply] at h2 ⊢
      rw [add_comm]
      exact h2
    have hE := a4b g τ hτ _ (LinearMap.range (symLinearMap g)) hL fun a ha =>
      ⟨upperTriangleCoords (ev τ (a.map ofReal)), sym_coords_of_isSymm (ev_isSymm hτ.1
        (isSymplecticLie_map Complex.ofRealHom (isSymplecticLie_of_mem_rs ha.1)))⟩
    have hr : Module.finrank ℂ (LinearMap.range (symLinearMap g)) ≤ Fintype.card (UpperTriangleIndex g) :=
      (LinearMap.finrank_range_le _).trans (by simp)
    unfold md
    omega

end SiegelZilberPink.AxSchanuelOnArc
