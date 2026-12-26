/- Reading edition
Uses homogeneous equations for closed subsets and finite relation families to transfer
boundary-free coset bounds to representatives of abelian division points.
-/

import P.AdditionalResults.C.CosetRepresentativeTransferCriteria
import P.AdditionalResults.A.AbelianHeightBoundsOffInfiniteCosets
import P.AdditionalResults.G.GenericPointsAndReducedDivisorBounds
import P.AdditionalResults.C.CommonArithmeticSizeBound
import P.AdditionalResults.N.NumberFieldTowerHeightTransfer

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial ArithmeticResults.LogCotangent2

open AbelianHeightBoundTransfer HomogeneousGenericPoints DivisionCosetBoundTransfer in
theorem division_coset_bound_of_boundary_free : DivisionCosetBoundTransfer := by
  classical
  intro hBase cut presentation hHeightBound finite_bounded_points α h K _ A r c X hX
  obtain ⟨n', σ, cutMap, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := exists_projective_group_model hBase presentation c
  obtain ⟨g, θ, hData, hGrowth2, hSize⟩ := exists_uniform_size_bound ω G σ
  have hirr := irreducible_zero_locus_empty hHeightBound hρ hΛ hf
  obtain ⟨GenericPointField, _, _, o, ξ, hXiBase, hXiSpan, hadj, hξ⟩ := exists_limit_of_approx (E := Algebraic2) hρ hirr
  have hgen := isGenericPoint_of_homogeneous_vanishing (ω := ω) hρ hΛ hXiBase hXiSpan hadj fun q m hq =>
    generic_aeval_zero_iff_vanishes hρ hirr hXiBase hξ hq
  refine ⟨g, fun d => (finite_bounded_points K r (Fin n) ρ ω G (α (g + d)) Algebraic2).toFinset.image (comapAdditiveEquiv f),
    fun F _ hKLeF P m z hP hm hz => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion hKLeF).toRingHom.toAlgebra
  have : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have hHasAlg : (m • f (.ofMul P)).Has2 fun l => algebraMap F Algebraic2 (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F', _, y, hH, hQ, hPQ, hCosetInLocus, hDegBound, hHeight⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω G span closed hΛ
    hData hGrowth2 GenericPointField o ξ hgen σ cutMap hSize F Algebraic2 (f (.ofMul P)) m z ((isOn_iff_of_chart_coordinates hf hσ P).2 hP) hm hHasAlg
  obtain ⟨F'', _, y'', hyLift3, hCoordEq, hrank, hGroundSpec⟩ := exists_ground_extension_same_height F' y
  have hApplySymm : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
  refine ⟨comapAdditiveEquiv f H, Finset.mem_image.2 ⟨H, by simpa using hH, rfl⟩, (f.symm Q).toMul, F'', ‹_›, y'',
    hyLift3, (hf _ _).1 ?_, ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [hApplySymm]
    simpa only [hCoordEq] using hQ
  · rw [mem_pulled_back_subgroup_iff, ofMul_mul, map_add, ofMul_inv, map_neg, hApplySymm, neg_add_eq_sub]
    exact hPQ
  · rw [← isOn_iff_of_chart_coordinates hf hσ, ofMul_mul, map_add, hApplySymm]
    exact hCosetInLocus _ ((mem_pulled_back_subgroup_iff f H b).1 hb)
  · rw [hrank, mul_comm]
    exact Nat.mul_le_mul_right _ hDegBound
  · rw [hGroundSpec]
    exact hHeight

end AbelianSetting2
