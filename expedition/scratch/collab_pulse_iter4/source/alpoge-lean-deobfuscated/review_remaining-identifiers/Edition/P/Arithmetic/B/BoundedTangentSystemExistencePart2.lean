/- Reading edition
Establishes existence of a tangent system with prescribed derivative evaluations and
coordinates represented by bounded integer polynomials over a number field.
-/

import P.Arithmetic.T.TangentSystemHeightIterationPart2
import P.Arithmetic.N.NonzeroExtensionJacobianNonsingularityPart2
import P.Arithmetic.N.NonzeroCoordinateExtensionSizeBoundsPart2

namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses NonzeroCoordinateExtension

theorem tangent_dimension_estimate : BoundedTangentCoordinateExtension := by
  intro k _ _ d g e N 𝓛 c a v ξ he hEPrime hg hS hV hξ ha
  have hr : 𝓛.s + extendedVarsCard 𝓛 a ξ ≤ d + N + 1 := by
    have h1 : Fintype.card (ComplementCoord 𝓛) = d - 𝓛.s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
    have h2 : 𝓛.s ≤ d := by simpa using Finset.card_le_univ (Finset.univ.map 𝓛.e)
    have h3 : Fintype.card (NonvanishingIndex a ξ) ≤ N := by
      simpa using Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => aeval a (ξ i) ≠ 0))
    simp only [extendedVarsCard, ExtendedVars, Fintype.card_sum, Fintype.card_unit]
    omega
  have hT : ∀ j : Fin 𝓛.s, j ∈ Finset.univ.map (wittSubstFamily 𝓛 a ξ).e := fun j =>
    Finset.mem_map_of_mem (wittSubstFamily 𝓛 a ξ).e (Finset.mem_univ j)
  refine ⟨extendedVarsCard 𝓛 a ξ, wittSubstFamily 𝓛 a ξ, c, trivialAbelianVariety 𝓛 a ξ, tangent2 𝓛 a ξ v, tangent2 𝓛 a ξ v,
    fun z => .inr ((finsetEnum 𝓛 a ξ).symm (.inr (.inr z))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, hr, rfl,
    extended_system_size 𝓛 a ξ hg hEPrime hξ, rfl, ?_, rfl, fun z => ⟨by simp [trivialAbelianVariety, auxiliaryValue], fun j => by
      simp [tangent2, auxiliaryTangent]⟩, extended_coord_eq_bounded_aeval 𝓛 a ξ he hξ⟩
  exact
    { ne_zero := extendedPoint_ne_zero ξ ha
      zero := fun i => extended_equation_vanishes ξ c hS (finsetEnum 𝓛 a ξ i)
      isGood2 := extended_jacobian_eval_ne_zero ξ c hS
      etale := ⟨fun i hi => absurd (hT i) hi, fun w hw _ => funext fun l => hw l (hT l)⟩
      dual := fun i j => rfl
      tangent := fun i m => extended_tangent_annihilates_equation ξ c hV i (finsetEnum 𝓛 a ξ m)
      A_inl := fun i j => rfl
      hSolutions2 := fun i => ⟨fun m => extended_tangent_annihilates_equation ξ c hV i (finsetEnum 𝓛 a ξ m),
        fun j hj => absurd (hT j) hj⟩ }

end ArithmeticCore.UniformExplicitBoundsForm
