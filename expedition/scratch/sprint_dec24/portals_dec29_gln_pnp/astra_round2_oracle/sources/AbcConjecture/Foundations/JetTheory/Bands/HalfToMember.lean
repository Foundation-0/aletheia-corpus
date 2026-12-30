module

public import AbcConjecture.Foundations.JetTheory.Bands.Degenerations
import AbcConjecture.Foundations.JetTheory.Bands.FrameSums.Ultralimit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open Member
theorem Half.exists_member (O : Obj K (FinitaryGL p)) (Q : Half O.a) (hQ : Q.Far) :
    ∃ (O' : Obj K (FinitaryGL p)) (d : EDegen O.a O'.a) (P : Member O'.a), (∀ v ≠ 0, P.F v = d.fil (Q.F v)) ∧
      ∀ G : Member O.a, Q.KeptBy G → ∃ G' : Member O'.a, d.Carries G G' ∧ Compat G' P :=
  Top.exists_member O Q hQ

end AbcFoundations.JetTheory
