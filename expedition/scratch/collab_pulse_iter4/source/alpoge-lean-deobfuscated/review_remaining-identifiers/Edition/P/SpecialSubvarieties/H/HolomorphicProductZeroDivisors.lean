/- Reading edition
Proves that if the pointwise product of two functions satisfying the holomorphy condition
vanishes identically, then one of the two functions is identically zero.
-/

import Mathlib
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
set_option autoImplicit false

namespace ThetaMatrixArithmetic

open Complex Filter Topology

theorem jacobian_transfer2 : AnalyticRigidity := by
  intro ι _ _ E J f g hf hg hfg
  by_contra hNonzero
  obtain ⟨hFNe, hg0⟩ := not_or.mp hNonzero
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by simpa using Function.ne_iff.mp hFNe
  obtain ⟨q', hq'⟩ : ∃ q', g q' ≠ 0 := by simpa using Function.ne_iff.mp hg0
  set w := q' - q with hw
  set e : ℂ → ℂ := fun t => exp ((Real.pi * ‖t‖ ^ 2 * normSq2 E J w / 2 : ℝ) : ℂ) with he
  set F : ℂ → ℂ := fun t => twistedTranslate E q f (degreeBlock J t w) * e t with hF
  set G : ℂ → ℂ := fun t => twistedTranslate E q g (degreeBlock J t w) * e t with hG
  have hFDiff : Differentiable ℂ F := hf.partitionEntropy q w
  have hGDiff : Differentiable ℂ G := hg.partitionEntropy q w
  have hFG : ∀ t, F t * G t = 0 := by
    intro t
    have h := hfg (degreeBlock J t w + q)
    calc F t * G t
        = (f (degreeBlock J t w + q) * g (degreeBlock J t w + q)) * (hIdem4 (logDeriv2 E q (degreeBlock J t w) / 2) * e t) ^ 2 := by
          simp only [hF, hG, twistedTranslate]
          ring
      _ = 0 := by rw [h, zero_mul]
  have hF0 : F 0 ≠ 0 := by
    have hcs : degreeBlock J 0 w = 0 := by simp [degreeBlock]
    simp only [hF, he, twistedTranslate, hcs, zero_add]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq) (exp_ne_zero _)
  have hG1Ne : G 1 ≠ 0 := by
    have hcs : degreeBlock J 1 w = w := by simp [degreeBlock]
    have hq'' : w + q = q' := by simp [hw]
    simp only [hG, he, twistedTranslate, hcs, hq'']
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq') (exp_ne_zero _)
  have hGEvZero : G =ᶠ[𝓝 0] 0 := by
    filter_upwards [hFDiff.continuous.continuousAt.eventually_ne hF0] with t ht
    exact (mul_eq_zero.mp (hFG t)).resolve_left ht
  have hGAnalytic : AnalyticOnNhd ℂ G Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hGDiff
  exact hG1Ne (hGAnalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) hGEvZero (Set.mem_univ 1))

end ThetaMatrixArithmetic
