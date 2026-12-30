module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

def biconeBidegree (g M : ℕ) : Characteristic g M ⊕ Characteristic g M → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

def biconePoint (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Characteristic g M ⊕ Characteristic g M → ℂ :=
  Sum.elim (thetaVector M τ) fun c => thetaFunction M τ z c

def BiconeDimensionBound : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ,
    ∀ s : Finset (MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (biconeBidegree g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} × (Fin g → ℂ) =>
          aeval (biconePoint M p.1.1 p.2) G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def ThetaBiconeTrdegBoundOf : Prop :=
  BiconeDimensionBound → ThetaBiconeTrdegBound

end AbcNumberFields.ThetaHeights
