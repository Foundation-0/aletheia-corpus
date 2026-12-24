/- Reading edition
Proves that translation operators compose up to an exponential phase, preserve the
holomorphy condition, and that finite linear combinations of functions satisfying that
condition still satisfy it.
-/

import Mathlib
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
set_option autoImplicit false

namespace ThetaMatrixArithmetic
open Matrix Complex

private lemma expTwoPiI_add (a b : ℝ) : hIdem4 (a + b) = hIdem4 a * hIdem4 b := by
  simp only [hIdem4, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma blockVector_add_left3 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    logDeriv2 E (x + y) z = logDeriv2 E x z + logDeriv2 E y z := by
  simp [logDeriv2, add_dotProduct]

private lemma blockVector_add_right3 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    logDeriv2 E x (y + z) = logDeriv2 E x y + logDeriv2 E x z := by
  simp [logDeriv2, mulVec_add, dotProduct_add]

private lemma continuous_pairing_right {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y : ι → ℝ) :
    Continuous fun p : ι → ℝ => logDeriv2 E y p := by
  unfold logDeriv2
  fun_prop

private lemma continuous_expTwoPiI : Continuous hIdem4 := by
  unfold hIdem4
  fun_prop

private lemma shift_shift2 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y z : ι → ℝ)
    (f : (ι → ℝ) → ℂ) : twistedTranslate E y (twistedTranslate E z f) = hIdem4 (logDeriv2 E z y / 2) • twistedTranslate E (y + z) f := by
  funext p
  simp only [twistedTranslate, Pi.smul_apply, smul_eq_mul, blockVector_add_right3, blockVector_add_left3]
  rw [show p + y + z = p + (y + z) by abel, ← mul_assoc, ← mul_assoc, ← expTwoPiI_add, ← expTwoPiI_add]
  congr 2
  ring

private lemma holomorphicAt_shift {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) (hf : IsHolomorphicAtIdentity E J f) : IsHolomorphicAtIdentity E J (twistedTranslate E y f) where
  cont := by
    have h1 := (continuous_expTwoPiI.comp ((continuous_pairing_right E y).div_const 2))
    have h2 := hf.cont.comp (continuous_id.add continuous_const : Continuous fun p : ι → ℝ => p + y)
    exact h1.mul h2
  partitionEntropy q w := by
    rw [shift_shift2]
    have h := (hf.partitionEntropy (q + y) w).const_mul (hIdem4 (logDeriv2 E y q / 2))
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using h

private lemma isHolomorphic_linear_combination {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (r : ℕ) (ξ : Fin r → ℂ) (f : Fin r → (ι → ℝ) → ℂ)
    (hf : ∀ i, IsHolomorphicAtIdentity E J (f i)) : IsHolomorphicAtIdentity E J fun p => ∑ i, ξ i * f i p where
  cont := continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).cont
  partitionEntropy q w := by
    have h : (fun t : ℂ => twistedTranslate E q (fun p => ∑ i, ξ i * f i p) (degreeBlock J t w) *
        exp ((Real.pi * ‖t‖ ^ 2 * normSq2 E J w / 2 : ℝ) : ℂ)) = fun t : ℂ => ∑ i, ξ i *
          (twistedTranslate E q (f i) (degreeBlock J t w) * exp ((Real.pi * ‖t‖ ^ 2 * normSq2 E J w / 2 : ℝ) : ℂ)) := by
      funext t
      simp only [twistedTranslate, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h]
    exact Differentiable.fun_sum fun i _ => ((hf i).partitionEntropy q w).const_mul _

theorem translation_rules_hold : FirstAuxIndex := by
  intro ι _ _ E J
  exact ⟨shift_shift2 E, fun y f hf => holomorphicAt_shift E J y f hf, fun r ξ f hf => isHolomorphic_linear_combination E J r ξ f hf⟩

end ThetaMatrixArithmetic
