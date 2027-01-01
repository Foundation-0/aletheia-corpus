import UniversalDet.IterationStepValue
import UniversalDet.LimitConcrete

/-! Assembly for a stage whose strict predecessors have been built.
No correctness or determinacy assertion about the current stage is
included in the induction input. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j : Ord} {g : Set P}

open Stages Order
variable {t : P} {z : Z} {B : Ord → Prop}

omit [Preorder P] in
theorem Levels.of_success (cut : ∀ h ∈ C.cuts, Stages.Cut M S h)
    (prev : ∀ j < T.endPt, Success M S j z (S j)) : Levels C S :=
  Levels.of_cuts cut (fun i hi => (prev i hi).level) (by
    intro i j le hj
    rcases le.eq_or_lt with rfl|lt
    · exact le_rfl
    · exact (prev j hj).above i lt)

namespace Staged
variable (d : Staged a S H) (e : Levels C S)

include d

theorem step (top : ∀ i < T.endPt, T.read t i = ∅) (empty : C.code t = ∅)
    (cut : ∀ h ∈ C.cuts, Stages.Cut M S h)
    (dc : Forcing.DC M) (s : Seed.Supply M)
    (prev : ∀ j < T.endPt, Success M S j ∅ (S j)) :
    ∃ x, Stages.Output M H T.endPt.toZFSet C.poset a.relation ∅ x ∧
      Success M S T.endPt ∅ x :=
  d.complete_at (Levels.of_success cut prev) top empty dc s prev

def concrete (top : ∀ i < T.endPt, T.read t i = ∅)
    (literal : ∀ i ≤ T.endPt, ∀ p, C.code (T.proj i p) = takeBelow i.toZFSet (C.code p))
    (cut : ∀ h ∈ C.cuts, Stages.Cut M S h)
    (direct : ∀ i ≤ T.endPt, B i → i ∈ C.cuts)
    (prev : ∀ j < T.endPt, Success M S j z (S j)) :
    Concrete a (d.tower (Levels.of_success cut prev)) (fun i => (S i).γ) B where
  pres := d.pres
  realized := d.realized _
  tokens := d.tokens _
  size := d.size _
  top := t
  empty := top
  tail := d.tail
  literal := literal
  direct := direct
  real _ := d.real
  all _ := d.all
  early _ := d.early _
  columns _ gen := d.columns (Levels.of_success cut prev) gen
    (fun i hi => (prev _ hi).adj i rfl)
    (fun i hi => (prev _ hi).advances_at (prev i ((lt_succ _).trans hi)) rfl)

end Staged

end
end UniversalDet.Iteration.Frame
