/- Reading edition
Combines logarithmic presentations, closed subgroup models, and finite relation families
to transfer degree and height bounds for semiabelian coset representatives.
-/

import P.AdditionalResults.C.CosetRepresentativeTransferCriteria
import P.AdditionalResults.C.CommonArithmeticSizeBound
import P.AdditionalResults.S.SemiabelianPointDivisibility
import P.AdditionalResults.G.GenericPointFromDivisibility
import P.AdditionalResults.S.SemiabelianBoundaryHeightTransfer

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial ArithmeticResults.LogCotangent2

open SemiabelianCosetBoundTransfer AbelianSetting2.AbelianHeightBoundTransfer AbelianHeightBoundTransfer in
theorem semiabelian_coset_bound_transfer : SemiabelianCosetBoundTransfer := by
  intro hCharts hProjModel presentation hClosedLocus closed_subgroup_structure hLogForm finite α β h K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, hEstimate⟩ := hLogForm K G
  have hDivisible : ∀ m : ℕ, m ≠ 0 → ∀ p : H.RationalPoint2 Algebraic2, ∃ q, m • q = p := by
    intro m hm p
    obtain ⟨Q, hQ⟩ := exists_semiabelian_pow_eq hCharts hProjModel presentation hClosedLocus closed_subgroup_structure K G m hm (e.symm p).toMul
    exact ⟨e (.ofMul Q), by rw [← map_nsmul, ← ofMul_pow, hQ, ofMul_toMul, AddEquiv.apply_symm_apply]⟩
  obtain ⟨L, _, _, o, ζ, hgen⟩ := exists_generic_point_of_divisible closed_subgroup_structure hρ H span closed hDivisible
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, hSigmaSpec, hσ⟩ := hEstimate X hX
  obtain ⟨g, θ, hData, hGrowth, hSigmaBound⟩ := AbelianSetting2.DivisionCosetBoundTransfer.exists_uniform_size_bound ω H σ
  have hfin := finite K r (Fin n) ρ ω H (α g) Algebraic2
  refine ⟨g, (hfin.image (comapAdditiveEquiv e)).toFinset, fun F _ hKLeF P z hz hP => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion hKLeF).toRingHom.toAlgebra
  have : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  obtain ⟨H', Q', F', hF', y, hHMem, hQ', hPQ, hon, hFinrankLe, hHeight⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω H span closed
    hData hGrowth L o ζ hgen σ hSigmaSpec hSigmaBound F Algebraic2 z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP)
  have hQe : e (.ofMul (e.symm Q').toMul) = Q' := by rw [ofMul_toMul, AddEquiv.apply_symm_apply]
  refine ⟨comapAdditiveEquiv e H', (Set.Finite.mem_toFinset _).2 ⟨H', hHMem, rfl⟩, (e.symm Q').toMul, F'.restrictScalars ℚ, hF',
    fun l => y l, fun x hx => F'.algebraMap_mem ⟨x, hx⟩, (he _ _).1 (by rw [hQe]; exact hQ'), ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [mem_pulled_back_subgroup_iff, ofMul_mul, ofMul_inv, map_add, map_neg, hQe, neg_add_eq_sub]
    exact hPQ
  · rw [hσ, ofMul_mul, map_add, hQe]
    exact hon _ ((mem_pulled_back_subgroup_iff e H' b).1 hb)
  · calc finrank ℚ (F'.restrictScalars ℚ) = finrank ℚ F * finrank F F' := (finrank_mul_finrank ℚ F F').symm
      _ ≤ α g * finrank ℚ F := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hFinrankLe
  · rw [← boundary_count_eq_boundary_norm_sum hΛ]
    exact hHeight

end AbelianSetting2.AbelianGroupModel
