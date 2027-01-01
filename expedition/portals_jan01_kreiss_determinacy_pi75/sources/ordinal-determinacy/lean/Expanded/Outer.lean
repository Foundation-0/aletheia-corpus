import Expanded.Application
import Expanded.Strict.Swap
import Expanded.Existence.Collapse

namespace UniversalDet.Expanded
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small TA Boundary MitchellChoice
open Measure MitchellChoice.Descent Cutoffs Integration Limit.Packing
variable {D K W G : Z} {Ω : Cardinal.{0}}

/-- All cardinal and support quantifiers refer to this one presentation. -/
structure Outside {D W G : Z} (a : Actual D W G) : Prop where
  old : MitchellChoice.Results D W
  algebra : Canonical.Scope D W
  proper : Canonical.Gap D W
  families : ∀ κ : Ord, CardinalIn W κ → Ordinal.omega0 < κ → RegularBound W κ → Common a κ
  each : ∀ κ : Ord, Measurable W κ →
    Common a κ ∧ Pair D W κ.toZFSet ∧ Measurable D κ ∧
      ∀ A ∈ W, ¬ Named.Applies (insert A D) W κ.toZFSet A
  normal : ∀ κ : Ord, CardinalIn W κ → ∀ U, OrdNormal W κ.toZFSet U →
    Measurable W κ ∧ Measurable D κ ∧ Trace D κ.toZFSet (U ∩ powers D κ.toZFSet) ∧
      ∃ A ∈ W, IsFunc κ.toZFSet (powers W κ.toZFSet) A ∧
        ∃ α ∈ W, AtRank W κ.toZFSet U α ∧
          Fiber D W κ.toZFSet A (U ∩ powers D κ.toZFSet) α
  successors : ∀ κ : Ord, Measurable W κ → CutAt D κ
  tests : ∀ κ : Ord, Measurable W κ →
    let I := κ.toZFSet
    ∃ i ≤ κ, ∃ M g, ∃ A ∈ W, IsFunc I (powers W I) A ∧ Tests a κ i M g A ∧
      Named.OneSequence W I A ∧ AllFamilies D M W I A ∧ Full D W I A ∧
      ∀ T α, Realized D W I T α → Three D W I A T α κ
  unbounded : Failures D W
  change : Boundary.OrdinalUA D ∧ TA.UA D ∧ ¬ Boundary.OrdinalUA W ∧ ¬ TA.UA W

theorem outside (j : Joint Ω D K W) (a : Actual D W G) : Outside a := by
  have same := legacy j a
  exact ⟨same,Canonical.on_pair j,Canonical.gap j same,fun _ => common j a,
    fun _ => many j a, fun _ c _ => any_normal j a c, fun _ => larger j,
    fun _ => three j a,failures j a,failure j a⟩

/-- Theorem G under the hypothesis of the specific restoration. -/
theorem restored (j : Joint Ω D K W) (b : Limit.Basis D) :
    ∃ G, ∃ a : Actual D W G, Outside a := by
  obtain ⟨G,a⟩ := existsActual j b
  exact ⟨G,a,outside j a⟩

end
end UniversalDet.Expanded
