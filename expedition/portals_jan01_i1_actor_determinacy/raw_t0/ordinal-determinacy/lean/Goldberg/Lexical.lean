import Goldberg.GameOrder

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

def SameTo (n x y : Z) := ∀ i ∈ n, ev x i = ev y i

def Earlier (n x y : Z) :=
  ∃ i ∈ n, SameTo i x y ∧ ev x i ∈ ev y i

def line (D K n : Z) := (prod (sequences D K) (sequences D K)).sep fun p =>
  Earlier n (right p) (left p)

theorem line_edge (x' : x ∈ sequences D K) (y' : y ∈ sequences D K) :
    pair x y ∈ line D K n ↔ Earlier n y x := by
  rw [line,mem_sep,left_pair,right_pair,and_iff_right (pair_mem_prod.mpr ⟨x',y'⟩)]

theorem line_fn (m : ModelsZF D) (k : K ∈ D) : Fn D (line D K) := by
  have z := m.empty
  have b := m.product (sequences_in m k) (sequences_in m k)
  unfold line Earlier SameTo left right
  model

theorem earlier_trans (k : K.IsOrdinal) (p : n ∈ omegaZ) (_y' : y ∈ sequences D K)
    (z' : z ∈ sequences D K) (a : Earlier n x y) (b : Earlier n y z) : Earlier n x z := by
  obtain ⟨i,t,e,g⟩ := a
  obtain ⟨j,u,h,d⟩ := b
  have w : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  have o := w.mem p
  rcases (o.mem t).mem_trichotomous (o.mem u) with s|rfl|s
  · exact ⟨_,t,fun _ l => (e _ l).trans (h _ ((o.mem u).mem_trans l s)),by rw [← h _ s]; exact g⟩
  · exact ⟨_,t,fun _ l => (e _ l).trans (h _ l),
      (k.mem (value (stream.mp z').2 (w.mem_trans t p))).mem_trans g d⟩
  · exact ⟨_,u,fun _ l => (e _ ((o.mem t).mem_trans l s)).trans (h _ l),by rw [e _ s]; exact d⟩

theorem earlier_split (k : K.IsOrdinal) (p : n ∈ omegaZ)
    (x' : x ∈ sequences D K) (y' : y ∈ sequences D K) :
    Earlier n x y ∨ Earlier n y x ∨ SameTo n x y := by
  by_cases r : SameTo n x y
  · exact Or.inr (Or.inr r)
  have z : ∃ i ∈ n, ev x i ≠ ev y i := by
    obtain ⟨i,b,c⟩ := not_forall₂.mp r
    exact ⟨_,b,c⟩
  obtain ⟨i,⟨b,c⟩,e⟩ := ZFSet.mem_wf.has_min {i | i ∈ n ∧ ev x i ≠ ev y i} z
  have w : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  have h : SameTo i x y := fun _ u => by_contra fun f => e _ ⟨(w.mem p).mem_trans u b,f⟩ u
  have s := w.mem_trans b p
  rcases (k.mem (value (stream.mp x').2 s)).mem_trichotomous
    (k.mem (value (stream.mp y').2 s)) with t|t|t
  · exact .inl ⟨_,b,h,t⟩
  · exact (c t).elim
  · exact .inr (.inl ⟨_,b,fun _ g => (h _ g).symm,t⟩)

theorem earlier_left (o : n.IsOrdinal) (h : SameTo n x y) (a : Earlier n y z) :
    Earlier n x z := by
  obtain ⟨i,t,p,g⟩ := a
  exact ⟨_,t,fun _ l => (h _ (o.mem_trans l t)).trans (p _ l),by rw [h _ t]; exact g⟩

theorem earlier_right (o : n.IsOrdinal) (h : SameTo n y z) (a : Earlier n x y) :
    Earlier n x z := by
  obtain ⟨i,t,p,g⟩ := a
  exact ⟨_,t,fun _ l => (p _ l).trans (h _ (o.mem_trans l t)),by rw [← h _ t]; exact g⟩

end
end VerificationMaster.Goldberg
