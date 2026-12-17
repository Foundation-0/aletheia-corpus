/- Reading edition
For each good prime, derive the window conditions and the width, order and
growth bounds for the line estimates from the wide-scale assumptions.
-/

import P.Arithmetic.A.AllLevelsApproximationAssembly

noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem parameters_at_each_prime : goodPrimeLineParameters := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ ArithmeticCore.Scales.tOfScale s :=
      (ArithmeticCore.Scales.le_T_of_le_million le_rfl).trans ok.1
  have hLeLam : ArithmeticCore.Scales.tOfScale s ≤ s.lam := by
    simpa using ok.pow_le_lam (a := 1) (by have := w.exponent; omega)
  have hLamLeJ : s.lam ≤ s.J := by simpa using ok.lam_pow_le_J (a := 1) (by have := K.be_lower_bound; omega)
  have hTwoLeJ : 2 ≤ s.J := by linarith
  have hTwoJLePow : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < ArithmeticCore.Scales.tOfScale s := by linarith
  refine ⟨⟨?_, by rw [ArithmeticCore.Scales.etaOfScale]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (ArithmeticCore.Scales.le_T (n : ℝ)).trans ok.1, ok.pow_le_lam w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [ArithmeticCore.Scales.etaOfScale, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end ArithmeticCore.E.PrimeLifting
