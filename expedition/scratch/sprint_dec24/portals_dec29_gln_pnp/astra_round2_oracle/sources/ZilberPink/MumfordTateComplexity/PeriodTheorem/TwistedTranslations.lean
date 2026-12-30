import Mathlib
import ZilberPink.MumfordTateComplexity.PeriodStatements
set_option autoImplicit false

namespace MumfordTateComplexity
open Matrix Complex

private lemma expTwoPiI_add₇ (a b : ℝ) : ee (a + b) = ee a * ee b := by
  simp only [ee, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma omegaForm_add_left {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    om E (x + y) z = om E x z + om E y z := by
  simp [om, add_dotProduct]

private lemma omegaForm_add_right {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    om E x (y + z) = om E x y + om E x z := by
  simp [om, mulVec_add, dotProduct_add]

private lemma continuous_intBilinForm {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y : ι → ℝ) :
    Continuous fun p : ι → ℝ => om E y p := by
  unfold om
  fun_prop

private lemma continuous_expTwoPiI₃ : Continuous ee := by
  unfold ee
  fun_prop

private lemma tr_tr {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y z : ι → ℝ)
    (f : (ι → ℝ) → ℂ) : Tr E y (Tr E z f) = ee (om E z y / 2) • Tr E (y + z) f := by
  funext p
  simp only [Tr, Pi.smul_apply, smul_eq_mul, omegaForm_add_right, omegaForm_add_left]
  rw [show p + y + z = p + (y + z) by abel, ← mul_assoc, ← mul_assoc, ← expTwoPiI_add₇, ← expTwoPiI_add₇]
  congr 2
  ring

private lemma hol_tr {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) (hf : Hol E J f) : Hol E J (Tr E y f) where
  cont := by
    have h1 := (continuous_expTwoPiI₃.comp ((continuous_intBilinForm E y).div_const 2))
    have h2 := hf.cont.comp (continuous_id.add continuous_const : Continuous fun p : ι → ℝ => p + y)
    exact h1.mul h2
  ent q w := by
    rw [tr_tr]
    have h := (hf.ent (q + y) w).const_mul (ee (om E y q / 2))
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using h

private lemma hol_sum {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (r : ℕ) (ξ : Fin r → ℂ) (f : Fin r → (ι → ℝ) → ℂ)
    (hf : ∀ i, Hol E J (f i)) : Hol E J fun p => ∑ i, ξ i * f i p where
  cont := continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).cont
  ent q w := by
    have h : (fun t : ℂ => Tr E q (fun p => ∑ i, ξ i * f i p) (cs J t w) *
        exp ((Real.pi * ‖t‖ ^ 2 * nsq E J w / 2 : ℝ) : ℂ)) = fun t : ℂ => ∑ i, ξ i *
          (Tr E q (f i) (cs J t w) * exp ((Real.pi * ‖t‖ ^ 2 * nsq E J w / 2 : ℝ) : ℂ)) := by
      funext t
      simp only [Tr, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h]
    exact Differentiable.fun_sum fun i _ => ((hf i).ent q w).const_mul _

theorem A1_holds : A1 := by
  intro ι _ _ E J
  exact ⟨tr_tr E, fun y f hf => hol_tr E J y f hf, fun r ξ f hf => hol_sum E J r ξ f hf⟩

end MumfordTateComplexity
