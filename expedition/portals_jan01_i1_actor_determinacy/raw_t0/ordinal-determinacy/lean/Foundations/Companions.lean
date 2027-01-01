import Foundations.Identify
import Foundations.AfterSolovay

/-! The companion consequences with the actual hierarchy and no
separate club-detection input. Other premises are explicit. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open Search.Code Construction UniversalDet.Bound
variable {Ω : Cardinal.{0}}

theorem simultaneous (v : Vopenka Ω) (lit : Successor.Literature N language)
    (n : NeemanAtExtendibles) (measures : Measure.Literature N) :
    ∃ D K W, Global D K W ∧ (N W).carrier = Successor.next restoration language D ∧
      D = (N W).carrier ∧ ∃ J < Ω.ord,
        (∀ i ≥ J, chain Ω language i = chain Ω language J) ∧
        ∀ x : Z, x ∈ chain Ω language J ↔ ∀ i < Ω.ord, x ∈ chain Ω language i := by
  obtain ⟨D,K,W,g,t,h⟩ := simultaneous_of_literature_neeman v lit n
  exact ⟨D,K,W,g,t,h ⟨detection lit,measures⟩⟩

theorem canonical (v : Vopenka Ω) (lit : Successor.Literature N language)
    (n : NeemanAtExtendibles) (measures : Measure.Literature N) :
    ∃ K W, Global (N W).carrier K W ∧ Uniform (N W).carrier W ∧ AllOrdinalPairs W :=
  canonical_of_inputs v lit n (detection lit) measures

end
end UniversalDet.Foundations.Berkeley
