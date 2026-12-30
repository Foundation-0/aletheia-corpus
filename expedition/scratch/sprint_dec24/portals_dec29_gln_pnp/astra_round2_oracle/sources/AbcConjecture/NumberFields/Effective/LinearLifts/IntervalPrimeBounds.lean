import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory

theorem roomAt : RoomAt := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ AbcNumberFields.LiftsT.tt s := (AbcNumberFields.LiftsT.T_num le_rfl).trans ok.1
  have htl : AbcNumberFields.LiftsT.tt s ≤ s.lam := by
    simpa using ok.pow_t (a := 1) (by have := w.exponent; omega)
  have hlJ : s.lam ≤ s.J := by simpa using ok.pow_lam (a := 1) (by have := K.beta_lower_bound; omega)
  have hJ : 2 ≤ s.J := by linarith
  have hJ9 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < AbcNumberFields.LiftsT.tt s := by linarith
  refine ⟨⟨?_, by rw [AbcNumberFields.LiftsT.eta]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (AbcNumberFields.LiftsT.T_self (n : ℝ)).trans ok.1, ok.pow_t w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [AbcNumberFields.LiftsT.eta, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end AbcNumberFields.E.LiftsS
