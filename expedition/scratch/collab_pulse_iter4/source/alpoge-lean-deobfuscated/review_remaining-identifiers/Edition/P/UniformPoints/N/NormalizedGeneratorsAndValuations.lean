/- Reading edition
Shows that dividing generators containing one by a nonzero generator preserves field
generation and characterizes quotient membership in a valuation subring.
-/

import P.UniformPoints.U.UniformLevelBoundReduction

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.HeightBaseChange
open IntermediateField Set
open DerivationHeights.Frame2.J (map_log_jacobian_det)
theorem adjoin_div_generator_eq_top {k K ι : Type} [Field k] [Field K] [Algebra k K] {x : ι → K} (h : adjoin k (range x) = ⊤) (o : 1 ∈ range x) {b : ι} (n : x b ≠ 0) :
    adjoin k (range fun l => x l / x b) = ⊤ := by
  obtain ⟨c, e⟩ := o
  refine top_unique (h.ge.trans (adjoin_le_iff.2 ?_))
  rintro _ ⟨l, rfl⟩
  have : x l / x b / (x c / x b) ∈ _ := (adjoin k (range fun l => x l / x b)).div_mem (subset_adjoin k _ ⟨l, rfl⟩) (subset_adjoin k _ ⟨c, rfl⟩)
  rwa [e, div_div_div_cancel_right₀ n, div_one] at this
theorem div_mem_iff_valuation_le {K : Type} [Field K] (O : ValuationSubring K) (g : K) {c : K} (n : c ≠ 0) : g / c ∈ O ↔ O.valuation g ≤ O.valuation c := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 n)]
theorem height_base_change_of_jacobian_bounds (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (jac : UniformPoints2.existsUnitJacobianMinor) (dvr_derivation_statement_of_inputs : UniformPoints2.jacobianMinorGivesChart) (htLower : UniformPoints2.existsPlaceWithLocalParameters) (hUniformStep : UniformPoints2.chartWronskianProperties) : UniformPoints2.localChartsCoverPlaces := by
  intro k K _ _ _ _ fg σ _ _ z D coordForm ι _ x top ac o scaleChain
  have t := fun b => adjoin_div_generator_eq_top top o (scaleChain b).1
  have j := fun b => jac k K fg σ z D coordForm ι _ (t b) ac (scaleChain b).2
  refine ⟨fun O b ⟨_, h, u, i, hValuation13, hu⟩ => ?_, fun m g h => UniformBounds2.mem_weightedDerivationSpace_iff.2 fun O hWeight => ?_⟩
  · obtain ⟨J, Δ, hJSpec17, v, tb⟩ := j b O (hAdaptedBasisProps k K fg σ O u i hValuation13).1.2 h
    exact ⟨J, dvr_derivation_statement_of_inputs k K fg σ z D coordForm ι _ (t b) J Δ O u i hJSpec17 tb h v hValuation13 hu⟩
  haveI : Nonempty ι := ⟨o.choose⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => O.valuation (x l)
  have mem : ∀ l, x l / x b ∈ O := fun l => (div_mem_iff_valuation_le O _ (scaleChain b).1).2 (hb l)
  obtain ⟨J, Δ, hJSpec17, v, tb⟩ := j b O hWeight.2 mem
  have n := pow_ne_zero m ((hDualDerivations k K fg σ _ tb).2 z D coordForm).1
  refine ⟨_, fun a => mem (J a), ?_⟩
  rw [one_mul, ← map_pow]
  refine (div_mem_iff_valuation_le O g n).1 (by_contra fun q => ?_)
  obtain ⟨O', u, i, hValuation13, hu, m', v', q'⟩ := htLower k K fg σ z D coordForm ι _ (t b) Δ hJSpec17.1 _ ⟨O, hWeight.2, mem, v, q⟩
  have := ((hUniformStep k K fg σ z D coordForm O' _ (hAdaptedBasisProps k K fg σ O' u i hValuation13).1.2 (dvr_derivation_statement_of_inputs k K fg σ z D coordForm ι _ (t b) J Δ O' u i hJSpec17 tb m' v' hValuation13 hu)).2.1 m g 1).1
    (h O' b ⟨(scaleChain b).1, m', u, i, hValuation13, hu⟩)
  rw [one_mul, ← map_pow] at this
  exact q' ((div_mem_iff_valuation_le O' g n).2 this)
end UniformPoints2.HeightBaseChange
