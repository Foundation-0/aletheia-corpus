import Foundations.Solovay
import UniversalDet.BoundScope

/-! Conditional integrations. The two remaining core inputs and both
canonical inputs stay visible. The external-games hypothesis is separate. -/
namespace UniversalDet.Foundations
noncomputable section
open Search.Code Construction UniversalDet.Bound
variable {Ω : Cardinal.{0}} {N : Z → Expanded} {L : Language}

theorem final_of_berkeley_neeman (b : BerkeleyInput) (n : NeemanAtExtendibles)
    (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ Uniform D W ∧ AllOrdinalPairs W ∧
      ModelsZFC W ∧ UnboundedExtendibles W ∧ UniversalOD W ∧ HOD.Every W :=
  Bound.final b solovay n v

theorem simultaneous_of_literature_neeman (v : Vopenka Ω)
    (lit : Successor.Literature N L) (n : NeemanAtExtendibles) :
    ∃ D K W, Global D K W ∧ (N W).carrier = Successor.next restoration L D ∧
      ((ClubGame.Detection N ∧ Measure.Literature N) → D = (N W).carrier ∧
        ∃ J < Ω.ord, (∀ i ≥ J, chain Ω L i = chain Ω L J) ∧
          ∀ x : Z, x ∈ chain Ω L J ↔ ∀ i < Ω.ord, x ∈ chain Ω L i) :=
  Construction.simultaneous v lit solovay n

theorem canonical_of_inputs (v : Vopenka Ω) (lit : Successor.Literature N L)
    (n : NeemanAtExtendibles) (detect : ClubGame.Detection N) (measures : Measure.Literature N) :
    ∃ K W, Global (N W).carrier K W ∧ Uniform (N W).carrier W ∧ AllOrdinalPairs W :=
  Bound.canonical v lit solovay n detect measures

end
end UniversalDet.Foundations
