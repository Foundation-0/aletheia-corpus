import AbcConjecture.NumberFields.AlgebraAtPrime.KoszulMembership
import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

theorem barVar_ne_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : FieldLetter r) :
    barVar p K r m y ≠ 0 := by
  have hv : (uni p (depOne r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : Var (depOne r m)) :=
    WittTaylor.uni_coeff (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : Var (depOne r m))
  have hx : barVar p K r m y = (uni p (depOne r m) K y).coeff 0 ^ p ^ (depOne r m y - 1) := by
    simp only [barVar, bar, aeval_X]
  rw [hx, hv]
  exact pow_ne_zero _ (X_ne_zero _)

theorem flatQuotUnique : FlatQuotUnique := by
  intro p _ r m g Pt Pt' h
  have h0 : (barVar p (AbcFoundations.JetTheory.Kb p) r m FieldLetter.al * barVar p (AbcFoundations.JetTheory.Kb p) r m FieldLetter.be) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (barVar_ne_zero p _ r m _) (barVar_ne_zero p _ r m _))
  exact mul_left_cancel₀ h0 h

end AbcNumberFields.A
