import AbcConjecture.NumberFields.Elimination.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.GridVanishing.Substitution

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

theorem spanOf : SpanOf := by
  intro hgrid d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn hΞ hθ hN hQ hω z
  refine mem_indGt.2 fun I hI => ?_
  have hdeg : D p K I Q ∈ weightedDegreeLE p dep K 1 N := mem_dLe.2 fun a ha =>
    (mem_dLe.1 (D_dLe I hQ) a ha).trans (sub_le_self _ (deg_nonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound d n M) →
      D p K I Q ∈ indGt dep K (auxiliaryPoint p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => mem_dGt.2 fun a ha => by
    have h1 := mem_dGt.1 (D_indGt I (hω ω h)) a ha
    have h2 : deg p (towerIndicator T) a ≤ deg p 1 a := deg_mono (fun l => by unfold towerIndicator; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (GridSpan.xi p n K dep Ξ) (D p K I Q) ∈ weightedDegreeLE p (constDepth d n) K 1 (M * θ) :=
    mem_dLe.2 fun a ha => (mem_dLe.1 (GridSpan.subst_dLe hn hΞ hdeg) a ha).trans hN
  have h0 := hgrid d n M p hp K θ _ hθ hsub fun ω h => GridSpan.subst_indGt hn ω (hind ω h)
  rw [← GridSpan.ev_subst hn z, h0, map_zero]

end AbcNumberFields.Elimination
