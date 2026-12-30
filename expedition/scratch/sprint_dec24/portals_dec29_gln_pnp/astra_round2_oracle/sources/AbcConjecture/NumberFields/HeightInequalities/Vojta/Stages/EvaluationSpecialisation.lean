module
public import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.StatementsAtPoint

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Vojta.Stages
open MvPolynomial AbcNumberFields.V.Rational
open AbcNumberFields.V (evalAt)

theorem evalSpecialize : EvalSpecialize := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, evalAt]
  | add p q hp hq => simp only [specialize, evalAt, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, evalAt, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end AbcNumberFields.Extra.Vojta.Stages
