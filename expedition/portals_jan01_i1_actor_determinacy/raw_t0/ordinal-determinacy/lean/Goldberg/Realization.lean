import Goldberg.Gluing

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

open Search.Code.Foundation Foundations

def interpreted (D I R : Z) := Lift.Collapse D I R (lengthOf D I R) (score D I R)

theorem mark_of_good (m : ModelsZF D) (g : I ⊆ Good D I R) (e : x ∈ I) :
    score D I R x ∈ D ∧ Label D I R x (score D I R x) := by
  obtain ⟨v,l,d⟩ := (good_iff.mp (g e)).2
  have u : score D I R x = v :=
    pickValue_eq (p := fun i => x ∈ I ∧ Label D I R x i)
      (fun _ t _ u f z => Label.unique m e t u f.2 z.2) l ⟨e,d⟩
  rw [u]
  exact ⟨l,d⟩

theorem interpret (m : ModelsZF D) (a : I ∈ D) (r : R ∈ D)
    (x : Decreases I R K H) : interpreted D I R := by
  have g : I ⊆ Good D I R := by
    suffices ∀ y : Z, ∀ u ∈ I, ev H u = y → u ∈ Good D I R from
      fun _ b => this _ _ b rfl
    intro y
    induction y using ZFSet.mem_wf.induction with
    | h y ih =>
      intro u t b
      apply good_of_children m a r t
      intro v s j
      exact ih _ (b ▸ x.2 _ t _ s j) _ s rfl
  have f := score_fn m a r
  refine ⟨im_mem m a f,graph_mem m a f,fun _ => im_iff,?_⟩
  intro u h z
  obtain ⟨v,t⟩ := mark_of_good m g h
  constructor
  · intro e
    obtain ⟨y,b,q,l⟩ := t.prev h v e
    obtain ⟨i,j⟩ := mark_of_good m g b
    exact ⟨_,b,q,Label.unique m b i (m.trans _ v e) j l⟩
  rintro ⟨y,b,q,rfl⟩
  obtain ⟨w,e,l⟩ := t.next h v b q
  obtain ⟨i,j⟩ := mark_of_good m g b
  rw [Label.unique m b i (m.trans _ v e) j l]
  exact e

theorem Assembled.interpreted (m : ModelsZF D) (h : Assembled D J K A I R) :
    interpreted D I R := by
  obtain ⟨i,_,r,_,⟨H,_,u⟩,_⟩ := h
  exact interpret m i r u

end
end VerificationMaster.Goldberg
