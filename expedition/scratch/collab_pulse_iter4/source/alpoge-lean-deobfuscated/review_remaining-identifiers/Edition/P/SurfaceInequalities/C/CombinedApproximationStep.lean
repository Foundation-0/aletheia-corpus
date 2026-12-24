/- Reading edition
Proves the combined approximation step by extracting auxiliary data from the first
quantitative input and merging the local approximation estimates into a single bound.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem combined_approx_step_proof : CombinedApproxStep := by
  intro T hb h1 h2 h3 h4 L Ω F _ _ _ _ _ _ t₀ hB X b hg A hA hf η hη
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := h1 L Ω F t₀ hB X b hg (η / 3) (by positivity)
  obtain ⟨S', M', P, p1, p2, hSMSpec⟩ := h4 L Ω F t₀ hB hg X b S M hM E μ hE A hA hf
  have μ1 : ∀ n : ℕ, b.1 (μ ^ n) ≤ 1 := fun n => by
    rw [map_pow]
    exact pow_le_one' hE.small.2.le n
  refine ⟨S', M', P, μ ^ 3, p1, pow_ne_zero _ hE.small.1, μ1 3, ?_, p2, fun φ hφ g hg' => ?_⟩
  · rw [map_pow, neg_log_pow]
    push_cast
    linarith
  obtain ⟨f, f1, f2, hfSpec⟩ := h3 L Ω F t₀ hB hg X b S M hM hE.base23 E hE.filtration11 A hA (μ • φ)
    ((hb L Ω F t₀ hB X b S M hM.pre 2).2.2.1 (smul_mem_integral_span hE.small.2.le (subset_integralSpan ((mem_congruenceSubspace_iff ..).mp hφ).1)))
    (hSMSpec φ hφ) g hg'
  convert add_mem_integral_span (integralSpan_mono_of_subset (fun _ h => subset_integralSpan (Set.mem_union_left (setProduct A (gaussSupNormUnitBall X b.1 30)) h))
    (h2 L Ω F t₀ hB hg X b S M hM E μ hE f f1 f2))
    (smul_mem_integral_span (μ1 2) (integralSpan_mono_of_subset (fun _ h => subset_integralSpan (Set.mem_union_right _ h)) hfSpec)) using 1
  simp only [Algebra.smul_def, map_pow]
  ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
