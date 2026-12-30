module

public import AbcConjecture.Foundations.WittJets.Definitions.LimitStructures
public import AbcConjecture.Foundations.Heights.Transfer.LimitCone02

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.WittJets
open Heights

structure Plus (X : ExactnessPredicate) (R : Regime) extends Setup R where
  exact : ∀ᶠ p in R.mostP, X p.2 (A.res p.2) R.n (ζ p) (kp p.1)
  normal : ∀ᶠ p in R.mostP, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) a,
    Unif (fun ω α => E α ω) →
      (ζ p E a).law = ProbabilityTheory.gaussianReal 0 (HCone.nrm (ζ p E a) ^ 2).toNNReal

end AbcFoundations.WittJets
