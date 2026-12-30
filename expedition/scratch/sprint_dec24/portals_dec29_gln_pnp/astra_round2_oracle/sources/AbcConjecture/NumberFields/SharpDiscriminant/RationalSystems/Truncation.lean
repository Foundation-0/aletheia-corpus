module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Defs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def relSpan {ι κ : Type} (w : ℝ) (r : Pt p κ (Jet K n ι)) : Submodule K (Jet K n ι) :=
  (dEq p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def denWitt : WittVector p (Jet K n (α ⊕ β)) := wittEval p K (fun a => uni p _ K (.inl a)) den

def correction : Pt p (α ⊕ β) (Jet K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -invClear n (denWitt p K n den)

def retraction [Finite α] [Finite β] (t : ℕ) : Jet K n (α ⊕ β) →ₗ[K] Jet K n (α ⊕ β) :=
  ∑ I ∈ lowSet p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((denWitt p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - levelWeight p I)) *
      ev K _ (correction p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end AbcNumberFields.SharpDiscriminant.RationalSystems
