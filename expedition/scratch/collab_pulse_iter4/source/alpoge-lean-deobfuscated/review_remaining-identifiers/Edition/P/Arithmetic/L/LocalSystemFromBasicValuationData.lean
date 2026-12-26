/- Reading edition
Uses the basic valuation hypotheses at a chosen point to establish the required system
property for the supplied function and local parameter.
-/

import P.Arithmetic.R.ResidueDerivationInvariantSystems

namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V
open scoped Classical

theorem system_of_basic_valuation_data (h : WithRecursionBounds) : CurveHeightHypotheses.System := by
  intro K L _ _ _ _ _ _ W hW f hf x u hu hD s hs
  obtain ⟨hFourthRoots, hb⟩ := (h.basic K L W hW).2.2.2.2 x
  obtain ⟨l1, -, hIndexCountLe, hCostLe, -⟩ := h.valuationBounds K L W hW f hf _ hFourthRoots
  obtain ⟨φ, m, mU, tr⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ compositeValuationSubring W x ∧ Transcendental K φ :=
    ((compositeValuationSubring W x).mem_or_inv_mem f).elim (fun a => ⟨f, .inl rfl, a, hf⟩) fun a =>
      ⟨f⁻¹, .inr rfl, a, fun b => hf (IsAlgebraic.inv_iff.1 b)⟩
  obtain ⟨G, g1, g2⟩ := h.finite K L W hW φ tr
  have l := l1 φ m mU
  have cl : hScaleBound10 W.toSubring φ ≤ localizedCoordinateSubring W f (compositeValuationSubring W x) := fun z hz =>
    (l z).2 ⟨1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩
  have gc : gen W.toSubring {φ} ≤ hScaleBound10 W.toSubring φ := fun z hz =>
    mem_integralClosureOfGenerator_iff.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  have cg : hScaleBound10 W.toSubring φ ≤ gen W.toSubring ((insert φ G : Finset L) : Set L) := fun z hz => by
    have := g2 z hz
    clear hz
    induction this using Submodule.span_induction with
    | mem y hy => exact mem_gen_of_mem (by simp [Finset.mem_coe.1 hy])
    | zero => exact Subring.zero_mem _
    | add y z _ _ a b => exact Subring.add_mem _ a b
    | smul a y _ b => exact Subring.mul_mem _ (gen_mono le_rfl (by simp) a.2) b
  refine ResidueDerivation.exists_quadratic_recursion_of_finset (R := W.toSubring) hu (fun z hz => (hb z).2.1.1 (hIndexCountLe hz)) hD (insert φ G)
    (le_trans (gen_le_iff.2 ⟨fun a ha => gc (algebraMap_mem_gen ha), fun z hz => ?_⟩) cl) (fun z hz => ?_) s hs
  · rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [gc (mem_gen_of_mem rfl), g1 hz]
  · obtain ⟨σ, a, b, c⟩ := (l z).1 hz
    exact ⟨σ, cg a, fun e => by simp [e] at b, hCostLe σ (cl a) b, cg c⟩

end ArithmeticCore.Pipeline.CurveHeightHypotheses
