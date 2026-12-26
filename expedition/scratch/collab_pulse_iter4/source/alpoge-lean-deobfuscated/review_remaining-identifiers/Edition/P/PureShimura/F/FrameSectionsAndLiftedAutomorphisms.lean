/- Reading edition
Studies frames admitting sections that intertwine adjoint actions and grading projections,
and lifts Lie algebra automorphisms of the target to automorphisms of the source through
such a section.
-/

import P.PureShimura.P.PAdicHeckeOrbitStatements
import P.PureShimura.W.WeightProjectorAndShiftMatrixAlgebra
import P.PureShimura.C.ComplexStructureProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix Complex PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.L
variable {D : Datum2} {s : TaggedSlotIndex} {E : Frame2 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q q' : SquareMatrix s.s.N ℂ} {x y : Vec2 D.n ℝ}
  {c z : Vec2 s.s.N ℂ}

variable (s) in
theorem hRelation3 : TaggedIndex s.H s.μ ℂ := (⟨s.hH.1.killingMatrix2.isUnit, by norm_num, fun i => by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ : TaggedIndex s.H s.μ ℚ).map (Rat.castHom ℂ)
variable (s) in
def scaledGradingVec : Vec2 s.s.N ℂ := I • (hRelation3 s).h
theorem projector_scaling_spec : IsNilpotentCube s.H.L (scaledGradingVec s) ∧ negProj (iSmulAd s.H.L (scaledGradingVec s)) = adjointProjector s.H (-s.μ) ℂ ∧ posProj (iSmulAd s.H.L (scaledGradingVec s)) = adjointProjector s.H s.μ ℂ := by
  have t : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1 := fun i => by
    have := abs_le.1 ((hRelation3 s).w i); omega
  rw [IsNilpotentCube, iSmulAd, scaledGradingVec, ad_smul, TaggedIndex.ad_gradingElement, smul_smul, I_mul_I, neg_one_smul]
  simp only [negProj, posProj, weightDiagonal2, adjointProjector, diagonal_neg, diagonal_mul_diagonal, diagonal_sub, diagonal_add, ← diagonal_smul]
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg diagonal (funext fun i => ?_) <;> rcases t i with h | h | h <;>
    norm_num [h, dotProduct_neg]
theorem adjoin_eq_ev {n : ℕ} (L : LieLattice2 n) (c : Vec2 n ℂ) : (negProj (iSmulAd L c))ᵀ * killingMatrix2 L ℂ = killingMatrix2 L ℂ * posProj (iSmulAd L c) := by
  have a : (iSmulAd L c)ᵀ * killingMatrix2 L ℂ = -(killingMatrix2 L ℂ * iSmulAd L c) := by
    rw [iSmulAd, transpose_smul, smul_mul_assoc, ad_transpose_killing, mul_smul_comm, smul_neg]
  rw [negProj, posProj, transpose_smul, smul_mul_assoc, mul_smul_comm, transpose_sub, transpose_mul]
  exact congrArg _ (by linear_combination (norm := noncomm_ring) (iSmulAd L c)ᵀ * a - a * iSmulAd L c - a)
theorem upper_iff_projection_fixed : Upper s.H.L (scaledGradingVec s) z ↔ adjointProjector s.H (-s.μ) ℂ *ᵥ z = z := by rw [Upper, projector_scaling_spec.2.1]
theorem lowerProj_absorb_iff_upperProj {c' : Vec2 s.s.N ℂ} : negProj (iSmulAd s.H.L c') * negProj (iSmulAd s.H.L c) = negProj (iSmulAd s.H.L c) ↔
    posProj (iSmulAd s.H.L c) * posProj (iSmulAd s.H.L c') = posProj (iSmulAd s.H.L c) := by
  simpa only [one_mul, mul_one] using mul_eq_iff_transpose_conj (g := 1) (g' := 1) (hRelation3 s).k (adjoin_eq_ev _ c) (adjoin_eq_ev _ c') (by simp)
theorem mem_upper_iff (finalCost : IsNilpotentCube s.H.L c) : Upper s.H.L (scaledGradingVec s) (scaledGradingVec s - c) ↔ adjointProjector s.H (-s.μ) ℂ * negProj (iSmulAd s.H.L c) = negProj (iSmulAd s.H.L c) ∧
    adjointProjector s.H s.μ ℂ * posProj (iSmulAd s.H.L c) = adjointProjector s.H s.μ ℂ := by
  have pp : ∀ {c}, IsNilpotentCube s.H.L c → ∀ v, Upper s.H.L c (negProj (iSmulAd s.H.L c) *ᵥ v) := fun {c} h v => by
    rw [Upper, mulVec_mulVec]
    refine congrArg (· *ᵥ v) ?_
    unfold IsNilpotentCube at h
    simp only [negProj, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ← mul_assoc, h]
    module
  rw [← projector_scaling_spec.2.1, ← projector_scaling_spec.2.2]
  refine ⟨fun u => ⟨ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.target_matches projector_scaling_spec.1 finalCost _).2 (pp finalCost v)),
    lowerProj_absorb_iff_upperProj.1 (ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.target_matches projector_scaling_spec.1 finalCost _).1 (pp projector_scaling_spec.1 v)))⟩,
    fun ⟨a, b⟩ => ?_⟩
  have a' := lowerProj_absorb_iff_upperProj.1 a
  have b' := lowerProj_absorb_iff_upperProj.2 b
  have e : ad s.H.L ℂ (I • (scaledGradingVec s - c)) = posProj (iSmulAd s.H.L (scaledGradingVec s)) - posProj (iSmulAd s.H.L c) + (negProj (iSmulAd s.H.L c) - negProj (iSmulAd s.H.L (scaledGradingVec s))) := by
    rw [ad_smul, ad_sub, smul_sub, ← iSmulAd, ← iSmulAd]
    simp only [negProj, posProj]
    module
  rw [projector_scaling_spec.2.1] at a b' e
  rw [projector_scaling_spec.2.2] at a' b e
  have w := fun i => abs_le.1 ((hRelation3 s).w i)
  suffices k : SubFamily s.H {v | 1 ≤ v ⬝ᵥ s.μ} (ad s.H.L ℂ (I • (scaledGradingVec s - c))) from upper_iff_projection_fixed.2 (projector_mulVec_of_supported (Λ := ⊤) fun i n => ⟨by
    have : 1 ≤ s.H.wt i ⬝ᵥ s.μ := (hRelation3 s).weightDifference k i (mul_ne_zero I_ne_zero n)
    have := w i
    rw [dotProduct_neg]; omega, trivial⟩)
  rw [e]
  refine SubFamily.add (fun i j n => ?_) fun i j n => ?_
  · have h1 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans (congrArg₂ (· - ·) SubmoduleModel a')) i j
    have h2 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans ((congrArg₂ (· - ·) SubmoduleModel b).trans (sub_self _))) i j
    generalize adjointProjector s.H s.μ ℂ - posProj (iSmulAd s.H.L c) = X at n h1 h2
    simp only [adjointProjector, mul_diagonal, diagonal_mul, Matrix.zero_apply] at h1 h2
    have := w i
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
  · have h1 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans (congrArg₂ (· - ·) a SubmoduleModel)) i j
    have h2 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans ((congrArg₂ (· - ·) b' SubmoduleModel).trans (sub_self _))) i j
    generalize negProj (iSmulAd s.H.L c) - adjointProjector s.H (-s.μ) ℂ = X at n h1 h2
    simp only [adjointProjector, mul_diagonal, diagonal_mul, Matrix.zero_apply, dotProduct_neg] at h1 h2
    have := w j
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
theorem weightTriangular_iff_upper (a : harm s.H.L q) (e : q * q' = 1) : isWeightTriangular s.H s.μ q ↔ Upper s.H.L (scaledGradingVec s) (scaledGradingVec s - q *ᵥ scaledGradingVec s) := by
  have e' := mul_eq_one_comm.1 e
  rw [mem_upper_iff (a.finalCost e projector_scaling_spec.1), a.scaling_zero_iff_components e, negProj_conj e', posProj_conj e', projector_scaling_spec.2.1, projector_scaling_spec.2.2, (hRelation3 s).lowerTriangular_iff_projector]
  exact ⟨fun ⟨h, k⟩ => ⟨by rw [← mul_assoc, k], by rw [← mul_assoc, ← mul_assoc, h, mul_assoc, e, mul_one]⟩, fun ⟨h, k⟩ =>
    ⟨by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) k,
      by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) h⟩⟩

variable (E S) in
structure coefficientSpace : Prop where
  e_mul_s_mul : ∀ z, E *ᵥ S *ᵥ z = z
  ad_intertwine3 : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v
  as : ∀ a z, ad D.L ℂ a *ᵥ S *ᵥ z = S *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z
  ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.complexAdjoint y *ᵥ v = 0
theorem eq_zero_of_killing_dot {v : Vec2 D.n ℂ} (k : ∀ z, z ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem)
  (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
theorem exists_section_of_surjective (u : Function.Surjective E.mulVec) (ad_intertwine3 : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v)
    (ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.complexAdjoint y *ᵥ v = 0) : ∃ S, coefficientSpace E S := by
  obtain ⟨T, t⟩ : ∃ T : Matrix (Fin D.n) (Fin s.s.N) ℂ, ∀ v z, v ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ T *ᵥ z = (E *ᵥ v) ⬝ᵥ killingMatrix2 s.H.L ℂ *ᵥ z :=
    ⟨(killingMatrix2 D.L ℂ)⁻¹ * (Eᵀ * killingMatrix2 s.H.L ℂ), fun v z => by
      rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (killing_det_ne_zero D.mem).isUnit, ← mulVec_mulVec, dotProduct_mulVec v,
        vecMul_transpose]⟩
  have as : ∀ a z, ad D.L ℂ a *ᵥ T *ᵥ z = T *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z := fun a z => sub_eq_zero.1 (eq_zero_of_killing_dot fun v => by
    rw [mulVec_sub, dotProduct_sub, t, ← neg_neg (v ⬝ᵥ _), ← killing_ad_mulVec_left, t, ad_intertwine3, killing_ad_mulVec_left, neg_neg, sub_self])
  obtain ⟨R, r⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (E * T).mulVecLin).2 fun z e =>
    (hRelation3 s).traceOrthogonal fun y => by
      obtain ⟨v, rfl⟩ := u y
      rw [mulVecLin_apply, ← mulVec_mulVec] at e
      refine (t v z).symm.trans ((killing_eq_trace_ad_mul _ _).trans (isNilpotent_trace_of_isNilpotent
        ⟨2, ext_iff_mulVec.2 fun w => ?_⟩).eq_zero)
      rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm _ w, as, mulVec_neg, as, mulVec_neg, as, e, ad_zero]
      simp)).exists_right_inv
  have l : ∀ z, R *ᵥ E *ᵥ T *ᵥ z = z := fun z => by
    rw [mulVec_mulVec z, mulVec_mulVec, mul_eq_one_comm.1 r, one_mulVec]
  have r' : ∀ z, E *ᵥ T *ᵥ R *ᵥ z = z := fun z => by rw [mulVec_mulVec _ E, mulVec_mulVec, r, one_mulVec]
  exact ⟨T * R, fun z => by rw [← mulVec_mulVec, r'], ad_intertwine3, fun a z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, as, ← l (_ *ᵥ R *ᵥ z), ← as, ad_intertwine3, r'], ker⟩
namespace coefficientSpace
variable (h : coefficientSpace E S)
include h
theorem haStep (z : Vec2 s.s.N ℂ) (v : Vec2 D.n ℂ) : ad D.L ℂ (S *ᵥ z) *ᵥ v = S *ᵥ ad s.H.L ℂ z *ᵥ E *ᵥ v := by
  rw [ad_mul_vec_antisymm, h.as, ad_mul_vec_antisymm, mulVec_neg, neg_neg]
theorem isFormula_set_eq (m : y ∈ D.X) : S *ᵥ E *ᵥ permutationTags y = permutationTags y := sub_eq_zero.1 (eq_zero_of_killing_dot fun z => by
  rw [killing_eq_trace_ad_mul, ad_sub, (ext_iff_mulVec.2 fun v => by
    rw [h.haStep, ← h.as, eq_comm, ← sub_eq_zero, ← mulVec_sub]
    exact (h.ker _).1 (by rw [mulVec_sub, h.e_mul_s_mul, sub_self]) y m : ad D.L ℂ (S *ᵥ E *ᵥ permutationTags y) = ad D.L ℂ (permutationTags y)), sub_self,
    mul_zero, trace_zero])
theorem mul_scaling_components_comm (a v : Vec2 D.n ℂ) : E *ᵥ negProj (iSmulAd D.L a) *ᵥ v = negProj (iSmulAd s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v ∧
    E *ᵥ posProj (iSmulAd D.L a) *ᵥ v = posProj (iSmulAd s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v := by
  simp only [negProj, posProj, iSmulAd, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.ad_intertwine3, and_self]
theorem projections_mulVec_intertwine (y : Vec2 D.n ℝ) : negProj (iSmulAd s.H.L (E *ᵥ permutationTags y)) * E = E * D.bracket2 y ∧ posProj (iSmulAd s.H.L (E *ᵥ permutationTags y)) * E = E * D.pm y := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec, upperProj_eq, pm_eq_lowerProj, h.mul_scaling_components_comm, implies_true, and_self]
theorem section_intertwines_projections (a : Vec2 D.n ℂ) (z : Vec2 s.s.N ℂ) : negProj (iSmulAd D.L a) *ᵥ S *ᵥ z = S *ᵥ negProj (iSmulAd s.H.L (E *ᵥ a)) *ᵥ z ∧
    posProj (iSmulAd D.L a) *ᵥ S *ᵥ z = S *ᵥ posProj (iSmulAd s.H.L (E *ᵥ a)) *ᵥ z := by
  simp only [negProj, posProj, iSmulAd, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.as, and_self]
theorem finalCost (m : y ∈ D.X) : IsNilpotentCube s.H.L (E *ᵥ permutationTags y) := ext_iff_mulVec.2 fun z => by
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (tripotent_of_mem_period (connectedComponentIn_subset _ _ m) : IsNilpotentCube D.L (permutationTags y))
  simpa only [iSmulAd, smul_mulVec, ← mulVec_mulVec, mulVec_smul, h.ad_intertwine3, h.e_mul_s_mul] using this
theorem isAut_unipotent_real (a : harm s.H.L q) (e : q * q' = 1) : coefficientSpace (q * E) (S * q') := by
  refine ⟨fun z => ?_, fun b v => ?_, fun b z => ?_, fun v => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, h.e_mul_s_mul, mulVec_mulVec, e, one_mulVec]
  · simp only [← mulVec_mulVec, h.ad_intertwine3, a.monoElt]
  · simp only [← mulVec_mulVec, h.as, (a.inv2 e).monoElt]
    rw [mulVec_mulVec _ q', mul_eq_one_comm.1 e, one_mulVec]
  · rw [← h.ker, ← mulVec_mulVec]
    exact map_eq_zero_iff q.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
end coefficientSpace
theorem frame_iff_exists_section (m : y ∈ D.X) : normProduct.Frame s.s y E ↔ (∃ S, coefficientSpace E S) ∧ Upper s.H.L (scaledGradingVec s) (scaledGradingVec s - E *ᵥ permutationTags y) := by
  have hNegMuIffWeightTwo : ∀ a, s.H.wt a ⬝ᵥ -s.μ = -1 ↔ s.s.w a = 2 := fun a => by
    have := s.hH.2.2 a; rw [dotProduct_neg, Fin.ext_iff, Fin.val_two]; omega
  have hMuIffWeightZero : ∀ a, s.H.wt a ⬝ᵥ s.μ = -1 ↔ s.s.w a = 0 := fun a => by
    have := s.hH.2.2 a; rw [Fin.ext_iff, Fin.val_zero]; omega
  have k : ∀ S, coefficientSpace E S → (Upper s.H.L (scaledGradingVec s) (scaledGradingVec s - E *ᵥ permutationTags y) ↔
      ∀ a, (s.s.w a ≠ 2 → E a ᵥ* D.bracket2 y = 0) ∧ (s.s.w a = 0 → E a ᵥ* D.pm y = E a)) := fun S h => by
    have c : ∀ P Q : SquareMatrix s.s.N ℂ, P * E = Q * E ↔ P = Q := fun P Q => ⟨fun e => ext_iff_mulVec.2 fun z => by
      rw [← h.e_mul_s_mul z, mulVec_mulVec (S *ᵥ z), e, mulVec_mulVec (S *ᵥ z)], fun e => by rw [e]⟩
    rw [mem_upper_iff (h.finalCost m), ← c (_ * negProj _), ← c (_ * posProj _), Matrix.mul_assoc, Matrix.mul_assoc, (h.projections_mulVec_intertwine y).1, (h.projections_mulVec_intertwine y).2,
      forall_and]
    refine and_congr ?_ ?_ <;> simp only [← Matrix.ext_iff, adjointProjector, diagonal_mul, hNegMuIffWeightTwo, hMuIffWeightZero] <;>
      refine forall_congr' fun a => ?_ <;> split_ifs with b <;> simp [b, funext_iff, mul_apply', vecMul, eq_comm]
  rw [normProduct.Frame, ← s.hH.2.1]
  refine ⟨fun ⟨a, b, c, _, d⟩ => ?_, fun ⟨⟨S, h⟩, u⟩ => ?_⟩
  · obtain ⟨S, h⟩ := exists_section_of_surjective (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin)
      (a.trans (Module.finrank_fin_fun ℂ).symm))) (fun a v => by rw [mulVec_mulVec, b, mulVec_mulVec]) c
    exact ⟨⟨S, h⟩, (k S h).2 d⟩
  have r : ∀ P : SquareMatrix s.s.N ℂ, (P * E).rank = P.rank := fun P => (rank_mul_le_left _ _).antisymm ((congrArg rank
    (ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, ← mulVec_mulVec, h.e_mul_s_mul])).trans_le (rank_mul_le_left _ S))
  refine ⟨by rw [← Matrix.one_mul E, r, rank_one, Fintype.card_fin], fun a => ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, h.ad_intertwine3, mulVec_mulVec], h.ker, ?_, (k S h).1 u⟩
  obtain ⟨a, b⟩ := (mem_upper_iff (h.finalCost m)).1 u
  rw [← projector_scaling_spec.2.2, ← lowerProj_absorb_iff_upperProj, projector_scaling_spec.2.1] at b
  rw [← (h.projections_mulVec_intertwine y).1, r, ((congrArg rank a.symm).trans_le (rank_mul_le_left _ _)).antisymm
      ((congrArg rank b.symm).trans_le (rank_mul_le_left _ _)), ← rank_transpose,
    ← rank_mul_eq_left_of_isUnit_det _ _ (hRelation3 s).k, adjointProjector_transpose_killing, rank_mul_eq_right_of_isUnit_det _ _ (hRelation3 s).k, adjointProjector, rank_diagonal]
  exact (Fintype.card_congr (s.s.low.trans (Equiv.subtypeEquivRight fun a => by simp [hMuIffWeightZero])).symm).trans (Fintype.card_fin _)

variable (E S) in
def lift (q : SquareMatrix s.s.N ℂ) : SquareMatrix D.n ℂ := S * q * E + (1 - S * E)
theorem lift_mulVec (v : Vec2 D.n ℂ) : lift E S q *ᵥ v = S *ᵥ q *ᵥ E *ᵥ v + (v - S *ᵥ E *ᵥ v) := by
  simp only [lift, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]
theorem lift_one : lift E S 1 = 1 := by rw [lift, Matrix.mul_one, add_sub_cancel]
theorem coefficientSpace.mulVec_lift (h : coefficientSpace E S) (v : Vec2 D.n ℂ) : E *ᵥ lift E S q *ᵥ v = q *ᵥ E *ᵥ v := by
  simp only [lift_mulVec, mulVec_add, mulVec_sub, h.e_mul_s_mul, sub_self, add_zero]
theorem coefficientSpace.lift_mul4 (h : coefficientSpace E S) : lift E S q * lift E S q' = lift E S (q * q') := ext_iff_mulVec.2 fun v => by
  rw [← mulVec_mulVec, lift_mulVec, h.mulVec_lift, lift_mulVec, lift_mulVec, ← mulVec_mulVec, add_sub_cancel_left]
theorem coefficientSpace.lift_isAutomorphism (h : coefficientSpace E S) (a : harm s.H.L q) : harm D.L (lift E S q) := fun b => ext_iff_mulVec.2 fun v => by
  simp only [← mulVec_mulVec, lift_mulVec, ad_add, ad_sub, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, h.as, h.haStep, h.ad_intertwine3,
    h.e_mul_s_mul, a.monoElt]
  abel
theorem coefficientSpace.frame_iff_lift_rel (h : coefficientSpace E S) (f : Upper s.H.L (scaledGradingVec s) (scaledGradingVec s - E *ᵥ permutationTags y)) (m : y ∈ D.X) (a : harm s.H.L q) (e : q * q' = 1) :
    x ∈ D.X ∧ normProduct.Frame s.s x (q' * E) ↔ N.movesTo D (lift E S q) y x := and_congr_right fun k => by
  have e' := mul_eq_one_comm.1 e
  have h' := h.isAut_unipotent_real (a.inv2 e) e'
  have c : ∀ z, q *ᵥ q' *ᵥ z = z := fun z => by rw [mulVec_mulVec, e, one_mulVec]
  rw [frame_iff_exists_section k, and_iff_right ⟨_, h'⟩, upperProj_eq]
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have := congrArg (S *ᵥ ·) (a.up e ((u.target_matches projector_scaling_spec.1 (h'.finalCost k) _).1 (f.sub2 u)))
    simp only [← mulVec_mulVec, c, ← (h.section_intertwines_projections _ _).1, sub_sub_sub_cancel_left] at this
    rwa [mulVec_sub q, c, mulVec_sub S, h.isFormula_set_eq k, ← add_zero (S *ᵥ _), ← sub_self (permutationTags y), ← congrArg (permutationTags y - ·) (h.isFormula_set_eq m),
      ← lift_mulVec] at this
  · have := (a.inv2 e).up e' ((h.mul_scaling_components_comm _ _).1.symm.trans (congrArg (E *ᵥ ·) u))
    rw [mulVec_sub, h.mulVec_lift, mulVec_sub, mulVec_mulVec _ q' q, e', one_mulVec, mulVec_mulVec] at this
    simpa only [sub_sub_sub_eq, add_sub_add_right_eq_sub, sub_add_cancel, sub_sub, add_sub_cancel] using
      f.sub2 ((f.target_matches projector_scaling_spec.1 (h.finalCost m) _).2 ((this.target_matches (h'.finalCost k) (h.finalCost m) _).1 this))

end PureShimura2.TangentSymplecticCorrespondence.Q
