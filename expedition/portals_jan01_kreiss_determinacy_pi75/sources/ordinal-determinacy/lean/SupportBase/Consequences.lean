import SupportBase.Levels
import VerificationMaster.Traces

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

variable {fixed : Bool}

theorem enumerate (m : ModelsZF D) (hx : X ∈ D) (h : F ∈ D)
    (tx : X.IsTransitive) (u : Sample fixed D X) (full : D = sectionL D X F)
    (s : A ∈ D) : ∃ I ∈ D, I.IsOrdinal ∧ ∃ G ∈ D,
    ∀ x ∈ A, ∃ i ∈ I, ∃ y ∈ Cantor D, (fixed = true → y = ∅) ∧ ev (ev G i) y = x := by
  have sa := s
  rw [full] at sa
  obtain ⟨α,t,v⟩ := (mem_section m hx h).mp sa
  obtain ⟨r,Y,_,q⟩ := presentations m hx h t u
  refine ⟨_,r.dom,r.ordinal,_,r.graph,?_⟩
  intro x k
  obtain ⟨f,_,⟨i,l,e⟩,y,a,b,d⟩ := q x (Construct.trans tx α _ v k)
  exact ⟨_,l,_,a,b,by rwa [ev_eq r.unique e]⟩

theorem section_choice (m : ModelsZF D) (a : A ∈ D) (full : D = sectionL D ∅ A) :
    ChoiceIn D := by
  intro B b p
  have l := m.union _ b
  obtain ⟨I,i,o,G,g,q⟩ := enumerate m m.empty a (by intro x h; exact (notMem_empty _ h).elim)
    (fixed := true) (.inl ⟨rfl,rfl⟩) full l
  let j := fun (Z' : Z) => I.sep fun k => ev (ev G k) ∅ ∈ Z'
  let d := fun Z' => ev (ev G (firstIn (j Z'))) ∅
  have z := m.empty
  have f : Fn D d := by unfold d firstIn j; model
  have e (X : Z) (h : X ∈ B) : d X ∈ X := by
    obtain ⟨x,hx⟩ := p _ h
    obtain ⟨k,u,y,_,w,t⟩ := q _ (mem_sUnion.mpr ⟨_,h,hx⟩)
    obtain rfl := w rfl
    have jx : j X ∈ D := (show Fn D j by unfold j; model).val (m.trans _ b h)
    have ne : (j X).Nonempty := ⟨_,mem_sep.mpr ⟨u,t.symm ▸ hx⟩⟩
    have v := VerificationMaster.SC.selection (pick m i o (fun _ t => t : I ⊆ I))
      jx sep_subset ne
    change ev (graphOn (powers D I) firstIn) (j X) ∈ j X at v
    rw [ev_graph (mem_powers.mpr ⟨jx,sep_subset⟩)] at v
    exact (mem_sep.mp v).2
  exact ⟨_,graph_mem m b f,graph_fn (fun x h => mem_sUnion.mpr ⟨_,h,e _ h⟩),
    fun _ h _ k => (pair_graphOn.mp k).2.symm ▸ e _ h⟩

theorem internal_section (lr : IsLR W D) : D = sectionL D (Cantor D) ∅ := by
  have m := lr.1.1
  have c := cantor_mem m
  have t := cantor_trans m
  refine ZFSet.ext fun x => ⟨fun k => lr.2 _
    ⟨Construct.model m c m.empty t,fun _ h => lr.1.2.1 (Construct.subset _ _ _ h),?_,?_⟩ k,
    fun k => Construct.subset _ _ _ k⟩
  · intro i h o
    have hi := lr.1.2.2.1 _ h o
    obtain ⟨α,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp o
    exact Construct.ordinal m c m.empty t hi
  rw [reals lr.1]
  exact fun _ h => (mem_section m c m.empty).mpr
    ⟨0,by simpa using m.empty,mem_stage.mpr (.inl h)⟩

end
end VerificationMaster.Support
