/- Reading edition
Bounds a genus-dependent constant by a tower function and combines it with a
fundamental-domain hypothesis to derive the extension degree bound and special-count
assembly.
-/

import P.SpecialSubvarieties.T.TowerArithmeticAndSpecialCounts
import P.MixedShimura.E.ExplicitBoundStatementsAndCardinalities
import P.SpecialSubvarieties.L.LevelIndexedStatementFramework

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.S
open Siegel2 MixedShimura2 MixedShimura2.SymmetricOrbitExtensions
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le)
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree

theorem dimension_constant_le_E_one {g R : ℕ} (hR : ScaleAtLeast65536 R) (h : g ≤ R) : Siegel2.N.reduce2 g ≤ E 1 R := by
  have a : Le 0 R g := .pairSub h
  have n : ∀ a, a ≤ 9 → Le 0 R a := fun a h => .of_nat2 (by omega)
  have n1 := n 1 (by omega)
  have hAtTwo := n 2 (by omega)
  exact GrowthBounds.le_E_one_of_Le hR ((segmentProfile hAtTwo (segmentProfile (segmentProfile (pow_le_of_le_max (ad a n1) hAtTwo) (pow_le_of_le_max (n 4 (by omega)) a))
    (ad (pow_le_of_le_max (ad hAtTwo (segmentProfile (segmentProfile hAtTwo (pow_le_of_le_max a hAtTwo)) (pow_le_of_le_max hAtTwo a))) a) n1))).mono (by norm_num))

theorem extension_degree_bound_of_hyp (prod_pow_bounds : Siegel2.N.SiegelReductionBound2) (h : BoundedLieEquationsStatement) : extensionDegreeBound2 := fun g M lv r R hR2 => by
  have hR : ScaleAtLeast65536 R := (lv.large_level.E 95).mono hR2.1
  have hg : g ≤ R := (Nat.le_add_right _ _).trans hR2.2
  obtain ⟨e, e1, e2⟩ := h g r (1 / Siegel2.N.reduce2 g) (by unfold Siegel2.N.reduce2; positivity) (E 1 R) (hR.E 1) (GrowthBounds.le_E_of_le 1 hg)
    (GrowthBounds.le_E_of_le 1 ((Nat.le_add_left _ _).trans hR2.2)) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (dimension_constant_le_E_one hR hg))
  rw [GrowthBounds.E_comp] at e1
  refine ⟨e, e1.trans (GrowthBounds.E_mono_index (by norm_num) R), fun 𝔥 T N a b c => ?_⟩
  obtain ⟨H, _, d1, d2, -⟩ := e2 𝔥 T N ⟨a.1, (prod_pow_bounds g).2 _ a.2.1, a.2.2⟩ b c
  exact ⟨H, fun k i j => (d1 k i j).1, d2⟩

theorem countingCurve_statement_holds (f : GrowthBounds.IsTrivialOn) (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) (prod_pow_bounds : Siegel2.N.SiegelReductionBound2) (hgZero2 : UniformThetaBoundsAndRelations) (cn : CountingToAnalyticCurve) (al : dimensionFormula 6)
    (ms : BoundedLieEquationsStatement) : SpecialCountAndDegreeBounds := special_count_and_degree_bounds f G l b prod_pow_bounds hgZero2 cn (fun g M h r 𝔲 D => (al g M h r 𝔲 D).1) (extension_degree_bound_of_hyp prod_pow_bounds ms)

end ZilberPink3.S
