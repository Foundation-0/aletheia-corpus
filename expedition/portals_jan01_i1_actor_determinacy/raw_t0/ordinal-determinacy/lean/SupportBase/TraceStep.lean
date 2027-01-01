import SupportBase.Consequences
import Coding.Regular
import Coding.Inner
import Coding.Trace
import SmallRange.Result

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

theorem covers (lr : IsLR W D) : Coding.Covers D := by
  have m := lr.1.1
  intro X h
  obtain ⟨I,i,o,G,g,q⟩ := enumerate m (cantor_mem m) m.empty (cantor_trans m)
    (fixed := false) (.inr ⟨rfl,rfl⟩) (internal_section lr) h
  refine ⟨_,i,o,_,g,?_⟩
  intro x a
  obtain ⟨i,k,y,l,_,p⟩ := q _ a
  exact ⟨_,k,_,l,p⟩

theorem regular (lr : IsLR W D) (t : Theta D K) :
    ∃ κ : Ord, K = κ.toZFSet ∧ Ordinal.omega0 ≤ κ ∧ CardinalIn D κ ∧
      Iteration.RegularBound D κ :=
  Coding.regular lr.1.1 t (covers lr)

theorem section_zfc (m : ModelsZF D) (a : A ∈ D) (h : K ∈ D) (o : K.IsOrdinal)
    (s : A ⊆ K) : ModelsZFC (sectionL D ∅ A) := by
  obtain ⟨_,b,_,v,f⟩ := Coding.inner m a h o s
  exact ⟨b,section_choice b v f⟩

theorem support_of_trace (lr : IsLR W D) (t : Theta D K)
    (a : A ∈ D) (s : A ⊆ K) (o : I.IsOrdinal) (u : IsMeasure D I U)
    (tr : U ∩ sectionL D ∅ A ∈ sectionL D ∅ A) : Carried D U := by
  have m := lr.1.1
  obtain ⟨sub,b,q,v,f⟩ := Coding.inner m a t.1 t.2.1 s
  obtain ⟨κ,rfl,k,c,r⟩ := Coding.downward m t (covers lr) sub ((q _ t.2.1).mpr t.1)
  have z := Coding.trace_measure b sub ((q _ o).mpr (dom u)) u tr
  obtain ⟨X,e,β,l,g⟩ := SmallRange.section_support m a (section_choice b v f) c k r s z
  exact Coding.carried m t sub u ⟨_,e,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l,g⟩

end
end VerificationMaster.Support
