/- Reading edition
Defines the Killing orthogonal of a rational subspace, characterizes membership after
scalar extension, and shows cell projection matrices exist and that a subspace meets its
orthogonal only trivially.
-/

import P.PureShimura.S.ScalarExtensionToSequenceQuotientRing

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup
open Matrix Module PureShimura2.L
variable {D : Datum2} {U U' V W : RationalSubspace D.n} {u u' : ℕ → SquareMatrix D.n ℤ}

theorem ad_mem_extend_of_rational (h : ∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ W) {y z : Vec2 D.n firstCoordsSubmodule} (a : y ∈ hStab2 U) (b : z ∈ hStab2 V) :
    ad D.L firstCoordsSubmodule y *ᵥ z ∈ hStab2 W := by
  rw [ad_mul_vec_antisymm]
  refine neg_mem (val_prod_le_add (fun x c => ?_) y a)
  rw [ad_mul_vec_antisymm, adjoint_ratEmbed]
  exact neg_mem (ratEmbed_mulVec_mem_baseChange (h x c) b)
theorem mem_extend_center_iff {y : Vec2 D.n firstCoordsSubmodule} : y ∈ hStab2 (D.lieCenter U) ↔ ∀ x ∈ hStab2 U, ad D.L firstCoordsSubmodule x *ᵥ y = 0 :=
  ⟨fun h _ a => eq_zero_of_mem_baseChange_bot (ad_mem_extend_of_rational (fun x b _ c => mem_centralizer_iff2.1 c x b) a h),
    fun h φ => mem_centralizer_iff2.2 fun x a => mulVec_dual_eq_zero (by rw [← adjoint_ratEmbed]; exact h _ (ratEmbed_mem_baseChange_iff.2 a)) φ⟩
def traceOrthogonal (D : Datum2) (U : RationalSubspace D.n) : RationalSubspace D.n :=
  ⨅ x ∈ U, LinearMap.ker (replicateRow (Fin 1) (killingMatrix2 D.L ℚ *ᵥ x)).mulVecLin
theorem mem_killing_orthogonal_iff {z : Vec2 D.n ℚ} : z ∈ traceOrthogonal D U ↔ ∀ x ∈ U, bounded_generated_field_properties D z x = 0 := by
  simp only [traceOrthogonal, Submodule.mem_iInf, LinearMap.mem_ker, bounded_generated_field_properties, dotProduct_comm z]
  exact forall₂_congr fun _ _ => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
theorem functional_killing_form_comm (φ : firstCoordsSubmodule →ₗ[ℚ] ℚ) (y : Vec2 D.n firstCoordsSubmodule) (x : Vec2 D.n ℚ) : φ (bounded_generated_field_properties D y (auxWidth x)) = bounded_generated_field_properties D (φ ∘ y) x := by
  rw [bounded_generated_field_properties, bounded_generated_field_properties, killingMatrix_ratEmbed, ratEmbed_mulVec, dotProduct_comm, dotProduct_comm (φ ∘ y)]
  exact congrFun (dual_comp_ratEmbed_mulVec φ (replicateRow (Fin 1) (killingMatrix2 D.L ℚ *ᵥ x)) y) 0
theorem mem_extend_killing_orthogonal_iff {y : Vec2 D.n firstCoordsSubmodule} : y ∈ hStab2 (traceOrthogonal D U) ↔ ∀ x ∈ hStab2 U, bounded_generated_field_properties D y x = 0 := by
  refine ⟨fun h x a => ?_, fun h φ => mem_killing_orthogonal_iff.2 fun x a => by rw [← functional_killing_form_comm, h _ (ratEmbed_mem_baseChange_iff.2 a), map_zero]⟩
  have := val_prod_le_add (g := replicateRow (Fin 1) y * killingMatrix2 D.L firstCoordsSubmodule) (W := ⊥) (fun z b => by
    rw [← mulVec_mulVec]
    exact funext fun _ => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      (functional_killing_form_comm φ y z).trans (mem_killing_orthogonal_iff.1 (h φ) z b)) x a
  rw [← mulVec_mulVec] at this
  exact congrFun this 0
theorem cell_projection_iff {N : ℕ} {v : SquareMatrix D.n ℤ} :
    D.IsCellProjection U N v ↔ 0 < N ∧ ∀ x, queryKey v *ᵥ x ∈ U ∧ ((N : ℚ) • (1 : SquareMatrix D.n ℚ) - queryKey v) *ᵥ x ∈ traceOrthogonal D U := by
  have e : ∀ a, ((N : ℚ) • (1 : SquareMatrix D.n ℚ) - queryKey v) *ᵥ matrixCentralizer a = (N : ℚ) • matrixCentralizer a - matrixCentralizer (v *ᵥ a) := fun a => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, int_cast_mulVec_rat]
  refine and_congr_right fun _ => ⟨fun h x => hStepLe3 (U := ⊤) (W := U.comap (queryKey v).mulVecLin ⊓
    (traceOrthogonal D U).comap ((N : ℚ) • (1 : SquareMatrix D.n ℚ) - queryKey v).mulVecLin) (fun a _ => ⟨?_, ?_⟩) trivial, fun h a => ⟨?_, ?_⟩⟩
  · exact (congrArg (· ∈ U) (int_cast_mulVec_rat v a)).mp (h a).1
  · exact (congrArg (· ∈ traceOrthogonal D U) (e a)).mpr (mem_killing_orthogonal_iff.2 (h a).2)
  · exact (congrArg (· ∈ U) (int_cast_mulVec_rat v a)).mpr (h _).1
  · exact mem_killing_orthogonal_iff.1 (e a ▸ (h _).2)
theorem exists_cell_projection {N : ℕ} (h : D.PrimePowerOrbitLocalSpec U N) : ∃ v, D.IsCellProjection U N v := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  refine ⟨of fun i j => b j i, cell_projection_iff.2 ⟨h.1, fun x => ?_⟩⟩
  rw [pi_eq_sum_univ' x, mulVec_sum, mulVec_sum]
  refine ⟨sum_mem fun j _ => ?_, sum_mem fun j _ => ?_⟩ <;> rw [mulVec_smul] <;> refine Submodule.smul_mem _ _ ?_
  · rw [mulVec_single_one]; exact p j
  · refine (congrArg (· ∈ traceOrthogonal D U) (funext fun i => ?_)).mp (mem_killing_orthogonal_iff.2 (q j))
    by_cases e : i = j <;> simp [matrixCentralizer, e]
theorem inf_killing_orthogonal_eq_bot {N : ℕ} {v : SquareMatrix D.n ℤ} (h : D.IsCellProjection U N v) : U ⊓ traceOrthogonal D U ≤ ⊥ := fun z ⟨a, b⟩ =>
  eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (funext fun i => by
    have e := mem_killing_orthogonal_iff.1 ((cell_projection_iff.1 h).2 (Pi.single i 1)).2 z a
    have e' := mem_killing_orthogonal_iff.1 b _ ((cell_projection_iff.1 h).2 (Pi.single i 1)).1
    rw [bounded_generated_field_properties, killing_symm] at e'
    rw [bounded_generated_field_properties, sub_mulVec, sub_dotProduct, e', sub_zero, smul_mulVec, one_mulVec, smul_dotProduct, single_dotProduct, one_mul] at e
    exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 h.1.ne'))

theorem k : K := fun D u u' w U U' h => by
  have g := (mapsSubspace_iff_baseChange w.c).1 h
  refine ⟨finrank_le_of_mapsTo w.i g, fun V V' h' => ?_, mapsSubspace_of_ratVectors w.c fun x a => ?_, (mapsSubspace_iff_baseChange w.symm.c).2 fun y a => mem_extend_center_iff.2 fun x b => ?_,
    fun r => ?_⟩
  · have g' := (mapsSubspace_iff_baseChange w.c).1 h'
    refine ⟨(mapsSubspace_iff_baseChange w.c).2 fun y a => mem_baseChange_inf (g y (baseChange_mono inf_le_left a)) (g' y (baseChange_mono inf_le_right a)),
      mapsSubspace_of_ratVectors w.c fun x a => ?_⟩
    obtain ⟨b, p, c, q, rfl⟩ := Submodule.mem_sup.1 a
    rw [map_add, mulVec_add]
    exact add_mem (baseChange_mono le_sup_left (g _ (ratEmbed_mem_baseChange_iff.2 p))) (baseChange_mono le_sup_right (g' _ (ratEmbed_mem_baseChange_iff.2 q)))
  · refine (Submodule.span_le (p := (((hStab2 (D.shiftDerivation U')).comap (smooth_hypersurfaces_result u).mulVecLin).restrictScalars ℚ).comap auxWidth)).2 ?_ a
    rintro _ ⟨b, p, c, q, rfl⟩
    show smooth_hypersurfaces_result u *ᵥ auxWidth _ ∈ hStab2 _
    rw [← ratEmbed_mulVec, ← adjoint_ratEmbed, w.h.monoElt]
    refine ad_mem_extend_of_rational (fun x a x' b => ?_) (g _ (ratEmbed_mem_baseChange_iff.2 p)) (g _ (ratEmbed_mem_baseChange_iff.2 q))
    exact Submodule.subset_span ⟨x, a, x', b, rfl⟩
  · rw [← w.symm.nonsing_inv_mul_eq_one x, ← w.symm.h.monoElt, mem_extend_center_iff.1 a _ (g x b), mulVec_zero]
  have g' := (eq_of_comp_equiv_symm_eq w.i g r).1
  refine ⟨(mapsSubspace_iff_baseChange w.symm.c).2 g', fun N v N' p d => ?_⟩
  obtain ⟨t, q⟩ := exists_cell_projection d
  obtain ⟨hNPos, p⟩ := cell_projection_iff.1 p
  obtain ⟨hNPrimePos, q'⟩ := cell_projection_iff.1 q
  have z : (N' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hNPrimePos.ne'
  have s : ∀ x, ((N / N' : ℚ) • queryKey t) *ᵥ x ∈ U' ∧ ((N : ℚ) • (1 : SquareMatrix D.n ℚ) - (N / N' : ℚ) • queryKey t) *ᵥ x ∈ traceOrthogonal D U' := fun x => by
    rw [show (N : ℚ) • (1 : SquareMatrix D.n ℚ) = (N / N' : ℚ) • (N' : ℚ) • 1 by rw [smul_smul, div_mul_cancel₀ _ z], ← smul_sub,
      smul_mulVec, smul_mulVec]
    exact ⟨U'.smul_mem _ (q' x).1, Submodule.smul_mem _ _ (q' x).2⟩
  have e : smooth_hypersurfaces_result (fun M => u M * v * u' M) = ratMatrixToAlgebra ((N / N' : ℚ) • queryKey t) := mulVec_injective (funext fun y => by
    rw [limMatrix_mul, limMatrix_mul, preservesLie_complexify, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero]
    refine eq_zero_of_mem_baseChange_bot (baseChange_mono (inf_killing_orthogonal_eq_bot q) (mem_baseChange_inf (sub_mem (g _ (ratEmbed_mulVec_mem_baseChange (fun x _ => (p x).1) (mem_baseChange_top _)))
      (ratEmbed_mulVec_mem_baseChange (fun x _ => (s x).1) (mem_baseChange_top _))) ?_))
    have a := sub_mem (ratEmbed_mulVec_mem_baseChange (fun x _ => (s x).2) (mem_baseChange_top y)) (mem_extend_killing_orthogonal_iff.2 fun x b => (congrArg _ (w.nonsing_inv_mul_eq_one x).symm).trans
      ((w.k _ _).trans (mem_extend_killing_orthogonal_iff.1 (ratEmbed_mulVec_mem_baseChange (fun x _ => (p x).2) (mem_baseChange_top (smooth_hypersurfaces_result u' *ᵥ y))) _ (g' x b))))
    rwa [map_sub, map_sub, map_smul, ratEmbed_one, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
      mulVec_sub, mulVec_smul, w.nonsing_inv_mul_eq_one, sub_sub_sub_cancel_left] at a)
  obtain ⟨v', ev⟩ := exists_int_of_limMatrix_eq_rat ((w.c.mul (.const v)).mul w.symm.c) e
  refine ⟨v', cell_projection_iff.2 ⟨hNPos, ev ▸ s⟩, (intCongr_iff_limMatrix_intertwines w.c w.c).2 ?_⟩
  rw [← ev, ← e, limMatrix_mul, limMatrix_mul, preservesLie_complexify, mul_assoc, w.symm.i, mul_one]

end PureShimura2.LinearGroup
