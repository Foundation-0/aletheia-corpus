/- Reading edition
Shows the Killing form and adjoint map commute with extending scalars to the auxiliary
field, that matrices preserving rational vectors are rational, and proves a pair
compatibility statement.
-/

import P.PureShimura.K.KillingOrthogonalComplementsAndProjections

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup
open Matrix Module PureShimura2.L

theorem killing_form_base_change (D : Datum2) (a b : Vec2 D.n ℚ) : bounded_generated_field_properties D (auxWidth a) (auxWidth b) = algebraMap ℚ firstCoordsSubmodule (bounded_generated_field_properties D a b) := by
  rw [bounded_generated_field_properties, bounded_generated_field_properties, killingMatrix_ratEmbed, ratEmbed_mulVec]; exact ((algebraMap ℚ firstCoordsSubmodule).map_dotProduct _ _).symm
theorem ad_comp_functional (D : Datum2) (φ : firstCoordsSubmodule →ₗ[ℚ] ℚ) (y : Vec2 D.n firstCoordsSubmodule) : ad D.L ℚ (φ ∘ y) = (ad D.L firstCoordsSubmodule y).map φ := by
  ext i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, map_sum, smul_eq_mul, mul_comm _ (Int.cast _), ← zsmul_eq_mul,
    map_zsmul, Function.comp]
theorem matrix_rational_of_preserves_rational {m n : ℕ} {g : weights5 m n firstCoordsSubmodule} (h : ∀ x, ∃ b, g *ᵥ auxWidth x = auxWidth b) : ∃ β, g = ratMatrixToAlgebra β := by
  choose b e using fun j => h (matrixCentralizer (Pi.single j 1))
  simp only [ratVecEmbed_single, mulVec_single_one] at e
  exact ⟨of fun i j => b j i, Matrix.ext fun i j => congrFun (e j) i⟩

theorem hIgnore : Transfer4 := fun D u u' w => by
  simp only [transports_iff_limMatrix w.c, transports_iff_limMatrix w.symm.c, ratCongr_iff_limMatrix_intertwines w.c w.c]
  refine ⟨fun a a' h => ⟨by rw [← h, w.symm.nonsing_inv_mul_eq_one], fun c => by rw [map_smul, map_smul, mulVec_smul, h], fun b b' h' =>
    ⟨by rw [map_add, map_add, mulVec_add, h, h'], by rw [← ratEmbed_mulVec, ← ratEmbed_mulVec, ← adjoint_ratEmbed, ← adjoint_ratEmbed, w.h.monoElt, h, h'],
      (algebraMap ℚ firstCoordsSubmodule).injective (by rw [← killing_form_base_change, ← killing_form_base_change, ← h, ← h', w.k]), fun e => ratVecEmbed_injective (by rw [← h, ← h', e])⟩,
    fun U U' c p => ratEmbed_mem_baseChange_iff.1 (h ▸ (mapsSubspace_iff_baseChange w.c).1 c _ (ratEmbed_mem_baseChange_iff.2 p)), by rw [← adjoint_ratEmbed, ← adjoint_ratEmbed, w.h, h], fun A e => ?_⟩,
    fun U U' h => mapsSubspace_of_ratVectors w.c fun x p => ?_, fun a B h => ?_, fun α β Q h => ?_⟩
  · subst e
    obtain ⟨B, rfl⟩ := exists_int_of_limMatrix_mulVec w.c h
    exact ⟨B, rfl, (congr_mulVec_iff_limMatrix w.c).2 h⟩
  · obtain ⟨b, q, e⟩ := h x p
    exact e ▸ ratEmbed_mem_baseChange_iff.2 q
  · obtain ⟨φ, p⟩ := exists_rat_retraction
    have e : ad D.L firstCoordsSubmodule (smooth_hypersurfaces_result u *ᵥ auxWidth a) = ratMatrixToAlgebra B := by rw [w.h.ad_mulVec_eq_conj w.i, adjoint_ratEmbed, h, mul_assoc, w.i, mul_one]
    have e' : B = ad D.L ℚ (φ ∘ (smooth_hypersurfaces_result u *ᵥ auxWidth a)) := by rw [ad_comp_functional, e]; exact Matrix.ext fun i j => (p _).symm
    exact ⟨_, sector_and_auxiliary_inputs fun ψ => ad_injective D.mem (by rw [ad_comp_functional, ad_comp_functional D ψ, adjoint_ratEmbed, ← e', e]), e'⟩
  · induction Q using Polynomial.induction_on with
    | C c => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, ratEmbed_one, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]
    | add p q a b => simp only [map_add, mul_add, add_mul, a, b]
    | monomial j c a =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval β), Polynomial.aeval_X, Polynomial.aeval_X, ratEmbed_mul, ratEmbed_mul,
        ← mul_assoc, a, mul_assoc, h, mul_assoc]

theorem pair_matching_compatibility : MatrixTransportAxioms := fun D D' u u' v v' α w w' => by
  simp only [transports_iff_limMatrix w.c, transports_iff_limMatrix w'.c, ratCongr_iff_limMatrix_intertwines w.c w'.c, intertwinerOn_iff_baseChange w.c w'.c, mapsSubspace_iff_baseChange w.c, mapsSubspace_iff_baseChange w.symm.c]
  have t : ∀ U U' (β : weights5 D'.n D.n ℚ), (∀ y ∈ hStab2 U, smooth_hypersurfaces_result v *ᵥ ratMatrixToAlgebra α *ᵥ y = ratMatrixToAlgebra β *ᵥ smooth_hypersurfaces_result u *ᵥ y) → (∀ y ∈ hStab2 U, smooth_hypersurfaces_result u *ᵥ y ∈ hStab2 U') →
      (∀ y ∈ hStab2 U', smooth_hypersurfaces_result u' *ᵥ y ∈ hStab2 U) → IsModularlyIntertwined v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧
        IsModularlyIntertwined v' (U'.map β.mulVecLin) (U.map α.mulVecLin) := fun U U' β h c c' => by
    refine ⟨mapsSubspace_of_ratVectors w'.c ?_, mapsSubspace_of_ratVectors w'.symm.c ?_⟩ <;> rintro _ ⟨x, p, rfl⟩ <;> rw [mulVecLin_apply, ← ratEmbed_mulVec]
    · rw [h _ (ratEmbed_mem_baseChange_iff.2 p)]; exact ratEmbed_mulVec_mem_baseChange (fun z q => Submodule.mem_map_of_mem (f := β.mulVecLin) q) (c _ (ratEmbed_mem_baseChange_iff.2 p))
    · rw [← w.nonsing_inv_mul_eq_one (auxWidth x), ← h _ (c' _ (ratEmbed_mem_baseChange_iff.2 p)), w'.symm.nonsing_inv_mul_eq_one]
      exact ratEmbed_mulVec_mem_baseChange (fun z q => Submodule.mem_map_of_mem (f := α.mulVecLin) q) (c' _ (ratEmbed_mem_baseChange_iff.2 p))
  refine ⟨fun β h => ⟨?_, fun l x => injective_restrict ?_⟩, fun U U' β h c => ⟨t U U' β h c, fun V i i' s => ?_⟩⟩
  · obtain ⟨a, b⟩ := t ⊤ ⊤ β (fun y _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (fun _ _ => mem_baseChange_top _) fun _ _ => mem_baseChange_top _
    rw [Submodule.map_top, Submodule.map_top] at a b
    exact le_antisymm (k D' v' v w'.symm _ _ b).1 (k D' v v' w' _ _ a).1
  · have e : ratMatrixToAlgebra β = smooth_hypersurfaces_result v * (ratMatrixToAlgebra α * smooth_hypersurfaces_result u') := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, w.i, Matrix.mul_one]
    have l' := homogeneous_trans (L := D.L) (L' := D'.L) (g :=                 ratMatrixToAlgebra α) fun a => by rw [ratEmbed_mulVec, adjoint_ratEmbed, adjoint_ratEmbed, ← ratEmbed_mul, ← ratEmbed_mul, l]
    rw [ratEmbed_mul, ratEmbed_mul, ← adjoint_ratEmbed, ← adjoint_ratEmbed, ← ratEmbed_mulVec,           e, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      w.symm.h, ← Matrix.mul_assoc (ratMatrixToAlgebra α), l', Matrix.mul_assoc, ← Matrix.mul_assoc (smooth_hypersurfaces_result v), w'.h, Matrix.mul_assoc]
  · have c' := (eq_of_comp_equiv_symm_eq w.i c (Nat.add_right_cancel ((Submodule.finrank_add_eq_of_isCompl i').trans
      (Submodule.finrank_add_eq_of_isCompl i).symm)).le).1
    have e : ∀ a ∈ U', (smooth_hypersurfaces_result v * ratMatrixToAlgebra α * smooth_hypersurfaces_result u') *ᵥ auxWidth a = auxWidth (β *ᵥ a) := fun a p => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h _ (c' _ (ratEmbed_mem_baseChange_iff.2 p)), w.nonsing_inv_mul_eq_one, ratEmbed_mulVec]
    obtain ⟨β₁, f⟩ := matrix_rational_of_preserves_rational (g := smooth_hypersurfaces_result v * ratMatrixToAlgebra α * smooth_hypersurfaces_result u') fun x => by
      obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (i'.sup_eq_top.ge (Submodule.mem_top (x := x)))
      obtain ⟨r, z, r'⟩ := s b q
      refine ⟨β *ᵥ a + z, ?_⟩
      rw [map_add, map_add, mulVec_add, e a p, ← r, ← mulVec_mulVec, w.symm.nonsing_inv_mul_eq_one, ← mulVec_mulVec, ratEmbed_mulVec, r']
    exact ⟨β₁, by rw [← f, Matrix.mul_assoc, w.symm.i, Matrix.mul_one], fun a p => ratVecEmbed_injective (by rw [← ratEmbed_mulVec, ← f, e a p])⟩

end PureShimura2.LinearGroup
