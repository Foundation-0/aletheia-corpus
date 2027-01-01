import Descent.Points

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical

def relocate (D K C H E : Z) :=
  (prod (prod K K) (prod K K)).sep fun p =>
    ∃ f ∈ atCell D K C H (left p), ∃ g ∈ atCell D K C H (right p),
      AE (ev H (left (left p))) fun i => pair (node f i) (node g i) ∈ E

def Lifts (D K C H : Z) (p q : Z → Z → Prop) :=
  ∀ i ∈ K, ∀ a ∈ K, ∀ b ∈ K, ∀ f ∈ reps D K C H i a, ∀ g ∈ reps D K C H i b,
    q (pair i a) (pair i b) ↔ AE (ev H i) fun j => p (node f j) (node g j)

namespace Atlas
variable (h : Atlas D K M N H C)
include h

theorem relocate_old (e : E ∈ D) : relocate D K C H E ∈ D := by
  have m := h.zf
  have k := dom h.last
  have g := h.fibres.1
  have t := at_fn m k h.compress.1 g
  have l := left_fn m
  have r : Fn D right := by unfold right; model
  have d := m.product k k
  unfold relocate node
  generalize atCell D K C H = f at t ⊢
  apply Rel.sep m (m.product d d)
  model

theorem realization (E : Z) : Lifts D K C H (fun z w => pair z w ∈ E)
    (fun z w => pair z w ∈ relocate D K C H E) := by
  intro i l a x b y f u g v
  change pair (pair i a) (pair i b) ∈ relocate D K C H E ↔ _
  rw [relocate,mem_sep,and_iff_right (pair_mem_prod.mpr
    ⟨pair_mem_prod.mpr ⟨l,x⟩,pair_mem_prod.mpr ⟨l,y⟩⟩)]
  simp only [atCell,left_pair,right_pair]
  refine ⟨?_,fun e => ⟨_,u,_,v,e⟩⟩
  rintro ⟨f',u',g',v',t⟩
  have q := h.fibres.atIndex l
  refine (((h.eqv l u u').and q (h.eqv l v v')).and q t).mono q ?_
  intro i _ h
  unfold node
  rw [h.1.1,h.1.2]
  exact h.2

end Atlas

theorem Lifts.swap {p q : Z → Z → Prop} (v : Lifts D K C H p q) :
    Lifts D K C H (fun x y => p y x) (fun x y => q y x) :=
  fun _ i _ a _ b _ f _ g => v _ i _ b _ a _ g _ f

end
end VerificationMaster.Descent
