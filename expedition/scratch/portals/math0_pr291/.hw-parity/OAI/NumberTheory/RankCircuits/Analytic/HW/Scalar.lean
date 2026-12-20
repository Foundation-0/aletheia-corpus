/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Table
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Edge

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open DirSeries
attribute [local instance] Zeta.ratGal

namespace Scalar

def one : Table where
  a _ := 1
  bound _ := by norm_num

lemma tone (s : ℂ) : one.tone s = Zeta.pitch ℚ (s+1/2) := by
  have h : diff one.coeff = fun q => (Zeta.von ℚ q : ℂ) := by
    ext q : 1
    rw [one.coeff_diff]
    simp [one, Zeta.von, Zeta.coeff_rat]
    rfl
  rw [Table.tone, h]
  rfl

def X (s : ℂ) := Zeta.xi ℚ (s+1/2)

lemma X_diff : Differentiable ℂ X :=
  (Zeta.xi_entire ℚ).comp (differentiable_id.add_const _)

end Scalar

end OAI.NumberTheory.RankCircuits.HW
