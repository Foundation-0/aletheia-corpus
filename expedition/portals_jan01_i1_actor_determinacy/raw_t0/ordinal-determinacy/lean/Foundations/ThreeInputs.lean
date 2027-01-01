import Foundations.Persistence
import Foundations.ReducedCompanions

/-! The three remaining mathematical hypotheses of this approach. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing

theorem persistence (h : TowerTheorem) : Persistence := by
  intro M m cnt large δ ext
  have sc := supercompact_of_extendible m.1 ext
  have unb := unbounded_supercompacts m.1 large
  have supply := h M m cnt unb
  obtain ⟨s,k⟩ := supply δ sc
  refine ⟨s,k.1.reps,?_⟩
  intro P R t g b ht cl small gen
  have v := b.zfc gen m.2
  have ns := supercompact_preserved b gen unb sc small
  obtain ⟨u,r⟩ := h _ v (extension_countable cnt g) (unbounded_preserved b gen unb) _ ns
  have fixed := fun S (a : OrdSet (N M).carrier S) =>
    fixed_inner m cnt unb supply.hereditary sc s k.1.reps k.2.1 k.comparison a
  exact ⟨u,Persist.persists m cnt (sc.2.1.limit m.1 sc.1.le) sc.2.1.1 s k.1.reps
    (sub M) fixed b ht cl (max_lt_iff.mp small).1 gen u r.1.reps⟩

namespace Three
open Construction UniversalDet.Bound
variable {Ω : Cardinal.{0}} (h : TowerTheorem) (a : Approximation) (n : NeemanAtExtendibles)
include h a n

theorem main : MainStatement := main_conditional h (persistence h) a n

theorem final (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ Uniform D W ∧ AllOrdinalPairs W ∧
      ModelsZFC W ∧ UnboundedExtendibles W ∧ UniversalOD W ∧ HOD.Every W :=
  final_conditional h (persistence h) a n v

theorem simultaneous (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ (N W).carrier = Successor.next restoration language D ∧
      D = (N W).carrier ∧ ∃ J < Ω.ord,
        (∀ i ≥ J, chain Ω language i = chain Ω language J) ∧
        ∀ x : Z, x ∈ chain Ω language J ↔ ∀ i < Ω.ord, x ∈ chain Ω language i :=
  simultaneous_conditional h (persistence h) a n v

theorem canonical (v : Vopenka Ω) :
    ∃ K W, Global (N W).carrier K W ∧ Uniform (N W).carrier W ∧ AllOrdinalPairs W :=
  canonical_conditional h (persistence h) a n v

end Three
end
end UniversalDet.Foundations.Berkeley
