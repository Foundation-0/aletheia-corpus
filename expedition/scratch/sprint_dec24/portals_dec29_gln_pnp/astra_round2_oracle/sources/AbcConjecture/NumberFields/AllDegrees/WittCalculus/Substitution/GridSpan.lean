import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Substitution.Statement
import AbcConjecture.NumberFields.Calculus.GridVanishing

open MvPolynomial
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials BlockC

theorem gridSpan_of (h₁ : GridSub.SubstEval) (h₂ : GridSub.SubstDegree) (h₃ : GridSub.SubstIndex) {B : ℕ → ℕ → ℕ → ℕ}
    (grid : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p → ∀ (N θ : ℝ) (Q : O (JetTheory.Kb p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weightedDegreeLE p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ indGt _ _ (auxiliaryPoint p _ ω) 1 θ) → Q = 0) :
    GridSpanWith B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn hΞ hθ hN hQ hω z
  refine mem_indGt.2 fun I _ => ?_
  have hdeg : D p (JetTheory.Kb p) I Q ∈ weightedDegreeLE p dep (JetTheory.Kb p) 1 N := mem_dLe.2 fun a ha =>
    (mem_dLe.1 (D_dLe I hQ) a ha).trans (sub_le_self _ (deg_nonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (JetTheory.Kb p) I Q ∈ indGt dep (JetTheory.Kb p)
        (Pt.frob (fun l => n - dep l) fun l => eval (auxiliaryPoint p (JetTheory.Kb p) ω) (Ξ l)) 1 θ :=
    fun ω h => mem_dGt.2 fun a ha => by
      have h1 := mem_dGt.1 (D_indGt I (hω ω h)) a ha
      have h2 : deg p (towerIndicator T) a ≤ deg p 1 a := deg_mono (fun l => by unfold towerIndicator; split_ifs <;> simp) a
      linarith
  have h0 := grid d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn hΞ hdeg)
    fun ω h => h₃ p _ ι dep d n Ξ (auxiliaryPoint p (JetTheory.Kb p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end AbcNumberFields.DegreeFree.Calc
