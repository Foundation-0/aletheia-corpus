/- Reading edition
Establishes the bundled localization and comparison properties of parameter local rings
above a base valuation subring, characterizing membership via unit-valuation denominators
in the integral closure and equality transfer between parameters.
-/

import P.Arithmetic.P.ParameterLocalRingTheory

namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing ParameterLocalRing

theorem parameter_local_ring_properties (h : HypDerivationReduction) : LocalRingStructure := by
  intro K L _ _ _ _ _ _ W hW f hf U hU
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, ci, -, -, -, -, cl, -⟩ := h.closure K L W hW f hf
  refine ⟨?_, local_ring_inv, local_ring_le_valuation_subring hU, fun _ => inv_mem_local_ring_of_val_eq_one, fun _ => mem_local_ring_of_is_integral, fun m => ?_, fun m x hx => ?_,
    fun U' hU' => local_ring_eq_iff_dominates hU hU', fun f' _ h' => ?_⟩
  · rintro φ (rfl | rfl) hφ x
    · exact (mem_approxClosure_iff hφ).trans (exists_congr fun _ => and_assoc)
    · rw [← local_ring_inv]
      exact (mem_approxClosure_iff hφ).trans (exists_congr fun _ => and_assoc)
  · refine le_antisymm (local_ring_le_valuation_subring hU) fun x hx => (mem_approxClosure_iff m.1).2 ?_
    exact (cl ⟨U, hU, f, m⟩ m x hx).imp fun _ => and_assoc.2
  · refine exists_scalar_sub_valuation_lt_one hU (local_ring_le_valuation_subring hU hx) fun hxMem => ?_
    obtain ⟨V, rfl⟩ : ∃ V : ResidualTranscendentalValuation L W, V.V = U := ⟨⟨U, hU, x, hxMem⟩, rfl⟩
    obtain ⟨_, -, mt, -⟩ := hV V
    obtain ⟨φ, hφ, e', e⟩ := exists_mem_or_inv_preserving_local_rings W V.V f
    have hNotGood : ¬ HasTranscendentalResidue K V.V φ := by
      rcases e' with rfl | rfl
      · exact m
      · exact fun c => m (show V ∈ residualTranscendenceLocus W f from ci ▸ c)
    obtain ⟨a, ha⟩ := not_not.1 (transcendental_iff_not_constant.not.1 ((mt φ).not.1 hNotGood))
    have alg : ∀ y ∈ hScaleBound10 W.toSubring φ, IsAlgebraic (ResidueField W) (V.reduce2 y) := fun y hy => by
      by_contra c
      obtain ⟨P, hP⟩ := exists_mem_ne_zero_order c
      obtain ⟨witness, hr⟩ := hb ⟨V, P⟩
      exact hP ((hr y).2.1.1 (integral_closure_le_valuation_subring witness ((hr φ).2.1.2 ⟨hφ, ha ▸ valuation_constant_le_one P a⟩) hy)).2
    obtain ⟨s, hs, hs'⟩ := (mem_approxClosure_iff hφ).1 (e _ ▸ hx)
    have s0 : s ≠ 0 := fun z => by simpa [z] using hs.2
    refine (mt x).1 hxMem ?_
    rw [← mul_div_cancel_left₀ x s0, V.reduce_div (integral_closure_le_valuation_subring hU hφ hs') hs.2, div_eq_mul_inv]
    exact (alg _ hs').mul (alg _ hs.1).inv
  · have le : localizedCoordinateSubring W f' U ≤ localizedCoordinateSubring W f U := h'.elim (local_ring_le_of_mem hU) fun c => local_ring_inv.ge.trans (local_ring_le_of_mem hU c)
    exact ⟨le, fun U' hU' e => (local_ring_eq_iff_dominates hU hU').2 fun x hx => (local_ring_eq_iff_dominates hU hU').1 e x (le hx)⟩

end ArithmeticCore.Pipeline
