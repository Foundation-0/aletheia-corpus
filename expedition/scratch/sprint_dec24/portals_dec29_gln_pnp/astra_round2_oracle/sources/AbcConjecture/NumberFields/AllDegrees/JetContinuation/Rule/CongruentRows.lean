import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.LawsStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets

namespace RuleCongr

variable {p : ℕ} [Fact p.Prime]

theorem rowVec_apply {A : Type} [Fintype A] (r : A → Witt p) (l : ℕ) :
    rowVec r l = ∑ k, if nameOf A k = l then r k else 0 := by
  unfold rowVec
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem rowVec_zero {A : Type} [Fintype A] (r : A → Witt p) : rowVec r 0 = 0 := by
  rw [rowVec_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : nameOf A k ≠ 0 := by simp [nameOf]
  simp [this]

theorem rowVec_name {A : Type} [Fintype A] (r : A → Witt p) (k : A) : rowVec r (nameOf A k) = r k := by
  rw [rowVec_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(nameOf A).injective.ne hb]
  · simp

theorem rowVec_congr {A : Type} [Fintype A] (n : ℕ) (r r' : A → Witt p)
    (h : ∀ k, (p : Witt p) ^ n ∣ r k - r' k) : (rowVec r).Congr n (rowVec r') := by
  intro l
  rw [rowVec_apply, rowVec_apply, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem rowVec_unimodular {A σ : Type} [Fintype A] {w : Matrix σ A (Witt p)} (hw : IsFrame w) (α : σ) :
    (rowVec (w α)).Unimodular := by
  have hne : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  exact ⟨nameOf A l, by rw [rowVec_name]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end RuleCongr

open RuleCongr in
theorem ruleCongr : RuleCongr := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have hline : ∀ α (j : Fin (m + 1)), R.Λ.line (rowVec (w α)) ((j : ℕ) + 1) =
      R.Λ.line (rowVec (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (rowVec_zero _) (rowVec_zero _) (rowVec_unimodular hw α) (by omega)
      (rowVec_congr _ _ _ (hc α))
  unfold ruleOf
  simp only [hline]

end AbcNumberFields.DegreeFree.Continued
