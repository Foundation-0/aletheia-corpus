import Goldberg.Assembly

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def relay (x y : Z) :=
  Between (left x) (left y) ∧ Between (right x) (right y) ∧
  region (left x) ⊆ region (right y) ∧ region (right x) ⊆ region (left y)

theorem relay_pred (m : ModelsZF D) : Pred₂ D relay := by
  have a := region_fn m
  have b := claims_fn m
  have c := labels_fn m
  have l : Fn D left := by unfold left; model
  have r : Fn D right := by unfold right; model
  unfold Pred₂ relay Between
  generalize region = g at a ⊢
  generalize claims = h at b ⊢
  generalize labelsOf = f at c ⊢
  generalize left = s at l ⊢
  generalize right = t at r ⊢
  repeat' first | apply a.use | apply b.use | apply c.use | apply l.use | apply r.use | modelStep

def Lineage (D A : Z) (f : ℕ → Z) :=
  Coded D f ∧ (∀ n, f n ∈ A) ∧ (∀ n, Between (f n) (f (n+1)))

theorem Growing.synchronize (gr : Growing D J K A) (dc : DC D) (a : p ∈ A) (b : q ∈ A) :
    ∃ f g : ℕ → Z, Lineage D A f ∧ Lineage D A g ∧ f 0 = p ∧ g 0 = q ∧
    (∀ n, region (f n) ⊆ region (g (n+1))) ∧ (∀ n, region (g n) ⊆ region (f (n+1))) := by
  have m := gr.model
  have d := m.product gr.old gr.old
  obtain ⟨R,r,_,e⟩ := Pullback.coded m d d (relay_pred m)
  have h : ∀ x ∈ prod A A, ∃ y ∈ prod A A, pair x y ∈ R := by
    intro x i
    obtain ⟨u,j,v,k,rfl⟩ := mem_prod.mp i
    obtain ⟨s,l,t,c⟩ := gr.moves _ j _ k
    obtain ⟨w,z,d',f⟩ := gr.moves _ k _ j
    have y := pair_mem_prod.mpr ⟨l,z⟩
    refine ⟨_,y,(e _ _).mpr ⟨i,y,?_⟩⟩
    simp only [relay,left_pair,right_pair]
    exact ⟨t,d',f,c⟩
  obtain ⟨u,j,x,y⟩ := dc _ d _ r h ⟨_,pair_mem_prod.mpr ⟨a,b⟩⟩
  have at_n (n : ℕ) : ev (playZ u) (natZ n) = (u n).val :=
    ev_eq (isFunc_iff.mp (play_isFunc _)).2.1 ((seqZ_apply _ _ _).mpr rfl)
  let f : ℕ → Z := fun n => left (u n).val
  let g : ℕ → Z := fun n => right (u n).val
  have s (n) : f n ∈ A ∧ g n ∈ A := by
    obtain ⟨_,l,_,k,w⟩ := mem_prod.mp (u n).property
    simp only [f,g,w,left_pair,right_pair]
    exact ⟨l,k⟩
  have c (n) := ((e _ _).mp (y n)).2.2
  refine ⟨f,g,⟨⟨fun i => left (ev (playZ u) i),by unfold left; model,fun n => congrArg left (at_n n)⟩,
    fun n => (s n).1,fun n => (c n).1⟩,⟨⟨fun i => right (ev (playZ u) i),
      by unfold right; model,fun n => congrArg right (at_n n)⟩,fun n => (s n).2,fun n => (c n).2.1⟩,
    ?_,?_,fun n => (c n).2.2.1,fun n => (c n).2.2.2⟩
  · rw [show f 0 = left (u 0).val from rfl,x]; exact left_pair
  rw [show g 0 = right (u 0).val from rfl,x]; exact right_pair

end
end VerificationMaster.Goldberg
