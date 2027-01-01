import Intrinsic.Result
import Cutoffs.Induction
import Cutoffs.Words

/-! A fixed internal Θ for all the binary equivalences and exclusions. -/
namespace UniversalDet.Expanded
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small TA Boundary Cutoffs
variable {D : Z}

def Binary (D : Z) :=
  ∃ δ : Ord, Theta D δ.toZFSet ∧
    (∀ ν : Ord, ν.toZFSet ∈ D → 2 ≤ ν →
      (Compares D (sequences D (2 : Ord).toZFSet) (sequences D ν.toZFSet) ↔ ν < δ)) ∧
    ∀ i ∈ omegaZ, ∃! β : Ord, SuccessorGraph D δ i β ∧
      ∀ τ : Ord, CardinalIn D τ → β < τ → Excluded D β τ

theorem binary (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) : Binary D := by
  obtain ⟨δ,k,_⟩ := theta_ordinal m
  refine ⟨δ,k,fun _ h l => (real_words m dc ta h l k).trans Ordinal.toZFSet_mem_toZFSet_iff,?_⟩
  intro i hi
  obtain ⟨β,q,r⟩ := finite_index m k.1 hi
  exact ⟨β,⟨q,fun _ c lt => theta_at_finite_ordinal m dc ta k q c lt⟩,fun x h => r x h.1⟩

end
end UniversalDet.Expanded
