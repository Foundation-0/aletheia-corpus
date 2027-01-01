import SupportBase.Generate

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

variable {r s t a b p q v T Y : Z}
open Recurrence

theorem least {P : Z → Prop} (h : ∃ a ∈ I, P a) :
    ∃ a ∈ I, P a ∧ ∀ k ∈ a, ¬ (k ∈ I ∧ P k) := by
  obtain ⟨a,ha,v⟩ := h
  obtain ⟨x,⟨c,h⟩,e⟩ := ZFSet.mem_wf.has_min {a : Z | a ∈ I ∧ P a} ⟨_,ha,v⟩
  exact ⟨x,c,h,fun k l z => e k z l⟩

theorem minimal (o : I.IsOrdinal) {P : Z → Prop} (h : ∃ a ∈ I, P a) :
    ∃ a ∈ I, P a ∧ ∀ k ∈ a, ¬ P k := by
  obtain ⟨a,b,c,d⟩ := least h
  exact ⟨a,b,c,fun k l h => d _ l ⟨o.1 _ b l,h⟩⟩

def More (Y L F T H i : Z) := (∃ l ∈ L, ∃ v ∈ Y, Offer L F H l v) ∨
    (∃ s ∈ i, ∃ t ∈ i, ∃ v ∈ Y, Combine Y T H i s t v)

theorem choose_next (o : L.IsOrdinal) (d : i.IsOrdinal)
    (m : More Y L F T H i) : ∃ y ∈ Y, Next Y L F T H i y := by
  by_cases h : ∃ l ∈ L, ∃ v ∈ Y, Offer L F H l v
  · obtain ⟨l,k,⟨v,hv,c⟩,a⟩ := minimal o h
    exact ⟨v,hv,hv,.inl ⟨l,k,c,fun _ b _ e u => a _ b ⟨_,e,u⟩⟩⟩
  obtain ⟨s,a,tv,p⟩ := minimal d (m.resolve_left h)
  obtain ⟨t,b,⟨v,c,z⟩,q⟩ := minimal d tv
  exact ⟨v,c,c,.inr ⟨fun _ i _ k u => h ⟨_,i,_,k,u⟩,_,a,_,b,z,
    fun _ i _ j _ k u => p _ i ⟨_,j,_,k,u⟩,fun _ j _ k u => q _ j ⟨_,k,u⟩⟩⟩

theorem first_eq (o : I.IsOrdinal) (s : a ∈ I) (t : b ∈ I)
    (p : a ∉ b) (q : b ∉ a) : a = b := by
  rcases Arena.compare (o.mem s) (o.mem t) with j|j|j
  · exact (p j).elim
  · exact j
  exact (q j).elim

theorem next_eq (o : L.IsOrdinal) (d : i.IsOrdinal)
    (f : UniqueValues F) (g : UniqueValues T) (h : UniqueValues H)
    (a : Next Y L F T H i x) (b : Next Y L F T H i y) : x = y := by
  obtain ⟨hx,s|⟨p,s,hs,t,ht,v,l,r⟩⟩ := a
  · obtain ⟨s,hs,v,l⟩ := s
    obtain ⟨hy,⟨t,ht,u,k⟩|⟨p,_⟩⟩ := b
    · obtain rfl := first_eq o hs ht (fun w => k _ w _ hx v) (fun w => l _ w _ hy u)
      exact f v.2.1 u.2.1
    exact (p _ hs _ hx v).elim
  obtain ⟨hy,⟨j,hj,u,_⟩|⟨_,j,hj,k,hk,u,m,n⟩⟩ := b
  · exact (p _ hj _ hy u).elim
  obtain rfl := first_eq d hs hj (fun w => m _ w _ ht _ hx v) (fun w => l _ w _ hk _ hy u)
  obtain rfl := first_eq d ht hk (fun w => n _ w _ hx v) (fun w => r _ w _ hy u)
  obtain ⟨_,_,_,_,_,_,_,e,a,b⟩ := v
  obtain ⟨_,_,_,_,_,_,_,e',a',b'⟩ := u
  obtain rfl := h e e'
  obtain rfl := h a a'
  exact g b b'

end
end VerificationMaster.Support
