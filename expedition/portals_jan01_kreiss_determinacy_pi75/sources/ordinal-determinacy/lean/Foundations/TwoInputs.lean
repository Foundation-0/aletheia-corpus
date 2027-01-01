import Foundations.TowerApproximation

/-! Two open mathematical inputs. Both are explicit in these
conditional conclusions. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing
namespace Two
open Construction UniversalDet.Bound
variable {Ω : Cardinal.{0}} (h : TowerTheorem) (n : NeemanAtExtendibles)
include h n

theorem main : MainStatement := main_conditional h (persistence h) (tower_approximation h) n

theorem final (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ Uniform D W ∧ AllOrdinalPairs W ∧
      ModelsZFC W ∧ UnboundedExtendibles W ∧ UniversalOD W ∧ HOD.Every W :=
  final_conditional h (persistence h) (tower_approximation h) n v

theorem simultaneous (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ (N W).carrier = Successor.next restoration language D ∧
      D = (N W).carrier ∧ ∃ J < Ω.ord,
        (∀ i ≥ J, chain Ω language i = chain Ω language J) ∧
        ∀ x : Z, x ∈ chain Ω language J ↔ ∀ i < Ω.ord, x ∈ chain Ω language i :=
  simultaneous_conditional h (persistence h) (tower_approximation h) n v

theorem canonical (v : Vopenka Ω) :
    ∃ K W, Global (N W).carrier K W ∧ Uniform (N W).carrier W ∧ AllOrdinalPairs W :=
  canonical_conditional h (persistence h) (tower_approximation h) n v

end Two
end
end UniversalDet.Foundations.Berkeley
