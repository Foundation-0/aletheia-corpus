import SmallRange.Earlier

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

/-- In a transitive ZFC world H = L[A] with A a subset of an internally regular
infinite cardinal K, every countably complete internal ultrafilter has a member
listed by a partial internal function on an ordinal in K. No ordinality
assumption on the support I is needed. -/
theorem obstruction (m : ModelsZFC M) (r : Regular M K) (a : A ∈ M) (s : A ⊆ K)
    (h : M = L M A) (u : IsMeasure M I U) : Supported M K U := by
  induction K using ZFSet.inductionOn generalizing M A I U with
  | _ K ih =>
    by_contra n
    let w : Frame M I K U := ⟨m,u,.inr r⟩
    obtain ⟨x,t,p⟩ := (Test.earlier_iff m.1 a w.index r.ordinal).mp (w.earlier r a s h n)
    have d := m.1.trans _ w.index t
    have b := m.1.intersection a d
    have e := r.ordinal.mem t
    have l : A ∩ x ⊆ x := fun _ q => (mem_inter.mp q).2
    have y := L.param m.1 b d e l
    obtain ⟨z,v,J,V,i,f⟩ := (Test.bad_iff (L.model m.1 b) (L.all m.1 b d e)).mp p
    exact f (ih x t z v y l (L.abs m.1 b y).symm i)

theorem small_support (m : ModelsZFC M) (c : CardinalIn M κ)
    (inf : Ordinal.omega0 ≤ κ) (reg : Iteration.RegularBound M κ)
    (a : A ∈ M) (s : A ⊆ κ.toZFSet)
    (h : M = Construct.sectionL M ∅ A) (u : IsMeasure M I U) :
    ∃ X ∈ U, ∃ β < κ, Limit.Packing.Lists M β.toZFSet X := by
  obtain ⟨X,d,b,t,l⟩ := obstruction m ⟨κ,rfl,c,inf,reg⟩ a s h u
  obtain ⟨β,e,rfl⟩ := Ordinal.mem_toZFSet_iff.mp t
  exact ⟨X,d,β,e,l⟩

theorem section_support (m : ModelsZF M) (a : A ∈ M)
    (z : ChoiceIn (L M A)) (c : CardinalIn (L M A) κ)
    (inf : Ordinal.omega0 ≤ κ) (reg : Iteration.RegularBound (L M A) κ)
    (s : A ⊆ κ.toZFSet) (u : IsMeasure (L M A) I U) :
    ∃ X ∈ U, ∃ β < κ, Limit.Packing.Lists (L M A) β.toZFSet X := by
  have x := L.param m a (Construct.subset _ _ _ c.1) (isOrdinal_toZFSet _) s
  exact small_support ⟨L.model m a,z⟩ c inf reg x s (L.abs m a x).symm u

end
end VerificationMaster.SmallRange
