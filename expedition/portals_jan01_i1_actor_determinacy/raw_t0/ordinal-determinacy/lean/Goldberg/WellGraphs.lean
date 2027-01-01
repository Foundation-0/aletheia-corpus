import Goldberg.FirstWitness

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

open Search.Code.Foundation

theorem bottom_good (m : ModelsZF D) (a : I ∈ D) (r : R ∈ D) (h : Bottom D I R) :
    I ⊆ Good D I R := by
  intro x i
  by_contra t
  let B := I.sep fun x => x ∉ Good D I R
  have g := good_in m a r
  have b : B ∈ powers D I := mem_powers.mpr ⟨Rel.sep m a (by model),sep_subset⟩
  obtain ⟨z,j,c,v⟩ := h _ b ⟨_,i,mem_sep.mpr ⟨i,t⟩⟩
  apply (mem_sep.mp c).2
  apply good_of_children m a r j
  intro y k e
  exact by_contra fun l => v _ k (mem_sep.mpr ⟨k,l⟩) e

theorem collapse_of_bottom (m : ModelsZF D) (a : I ∈ D) (r : R ∈ D) (h : Bottom D I R) :
    interpreted D I R := by
  have g := bottom_good m a r h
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


theorem bottom_of_rank {f : Z → Z} (q : ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ R → f y ∈ f x) :
    Bottom D I R := by
  intro B _ e
  obtain ⟨x,i,b⟩ := e
  obtain ⟨_,⟨x,i,b,rfl⟩,w⟩ := ZFSet.mem_wf.has_min {u | ∃ x ∈ I, x ∈ B ∧ f x = u} ⟨_,x,i,b,rfl⟩
  exact ⟨_,i,b,fun _ j t h => w _ ⟨_,j,t,rfl⟩ (q _ i _ j h)⟩

theorem collapse_unique (m : ModelsZF D) (a : I ∈ D) (r : R ∈ D) {f : Z → Z}
    (h : ∀ x ∈ I, ∀ u, u ∈ f x ↔ ∃ y ∈ I, pair x y ∈ R ∧ f y = u) (e : x ∈ I) :
    score D I R x = f x := by
  have v (x) (i : x ∈ I) (y) (j : y ∈ I) (c : pair x y ∈ R) : f y ∈ f x :=
    (h _ i _).mpr ⟨_,j,c,rfl⟩
  have k := collapse_of_bottom m a r (bottom_of_rank v)
  suffices ∀ u : Z, ∀ x ∈ I, f x = u → score D I R x = f x from this _ _ e rfl
  intro u
  induction u using ZFSet.mem_wf.induction with
  | h u ih =>
    intro x i t
    subst u
    ext z
    rw [k.members _ i,h _ i]
    apply exists_congr
    intro y
    apply and_congr_right
    intro j
    apply and_congr_right
    intro b
    rw [ih _ (v _ i _ j b) _ j rfl]

end
end VerificationMaster.Goldberg
