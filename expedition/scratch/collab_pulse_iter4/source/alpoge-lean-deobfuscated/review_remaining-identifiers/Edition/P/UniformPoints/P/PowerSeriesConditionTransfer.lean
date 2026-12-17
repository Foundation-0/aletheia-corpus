/- Reading edition
Transfers the order bound on powers to intermediate fields by comparing Taylor expansions. The
comparison uses a transcendence basis of the intermediate field and symmetry of Taylor vanishing.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.P.PowerSeriesOrderDimensionEstimate
import P.AdditionalResults.T.TranscendenceDegreeVanishingRelations
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.Construction24.C
open UniformBounds2 MvPowerSeries

theorem relative_growth_of_power_bounds_of_taylor (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hTaylorExpansion : UniformBounds2.TaylorExpansionProperties) (taylorVanishing : UniformBounds2.TaylorVanishingSymmetry) : UniformPoints2.C.RelativeGrowthOfPowerBounds := by
  intro k K _ _ _ _ hg n t D τ U T fg b cp E q hq i p
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans hq)
  have hz := hs.comp_equiv e.symm
  have hFinGenE := fg_of_finite_transcendence_basis (K := K) T.fg hz
  obtain ⟨D', f, -⟩ := (hDualDerivations k E hFinGenE (Fin q) _ hz).1
  obtain ⟨τ', T'⟩ := (hTaylorExpansion.1 k E hFinGenE (Fin q) _ D' f).1
  refine finrank_le_of_powerSeries_order_le τ' T'.const (fg.pow i) (fun m u c => (hTaylorExpansion.2 k E K T.fg hg q _ D' τ' U T' fg m u c).1) ?_
  rintro _ ⟨m, u, c, hu, rfl⟩ s0
  have hOrderEq : (filteredWindow τ' u c).order = (filteredWindow τ u fun i => algebraMap E K (c i)).order := ENat.eq_of_forall_natCast_le_iff fun N => (TranscendenceDescentArguments.order_ge_iff_lowOrderVanishing taylorVanishing T T' u c).trans (TranscendenceDescentArguments.order_ge_iff_lowOrderVanishing taylorVanishing T T u _).symm
  exact hOrderEq ▸ cp i p _ ⟨m, u, _, hu, rfl⟩ fun h => s0 (order_eq_top_iff.1 (hOrderEq.trans (order_eq_top_iff.2 h)))
end UniformPoints2.Construction24.C
