import Foundations.Measures
import Foundations.Reduction

/-! On this route the primary and both identification conclusions
now have exactly the same four outstanding mathematical hypotheses. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open Search.Code Construction UniversalDet.Bound
variable {Ω : Cardinal.{0}} (h : TowerTheorem) (p : Persistence) (a : Approximation)
  (n : NeemanAtExtendibles)
include h p a n

theorem simultaneous_conditional (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ (N W).carrier = Successor.next restoration language D ∧
      D = (N W).carrier ∧ ∃ J < Ω.ord,
        (∀ i ≥ J, chain Ω language i = chain Ω language J) ∧
        ∀ x : Z, x ∈ chain Ω language J ↔ ∀ i < Ω.ord, x ∈ chain Ω language i :=
  simultaneous v (literature h p a) n (measure_literature h)

theorem canonical_conditional (v : Vopenka Ω) :
    ∃ K W, Global (N W).carrier K W ∧ Uniform (N W).carrier W ∧ AllOrdinalPairs W :=
  canonical v (literature h p a) n (measure_literature h)

end
end UniversalDet.Foundations.Berkeley
