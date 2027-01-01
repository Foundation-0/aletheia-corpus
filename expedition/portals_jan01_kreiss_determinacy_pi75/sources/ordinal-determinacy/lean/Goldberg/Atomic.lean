import Goldberg.Twins

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

namespace Realizes
variable (re : Realizes D A I R)
include re

theorem same_image (a : x ∈ I) (b : y ∈ I) :
    score D I R x = score D I R y ↔ Twins I R x y := by
  have g := re.result
  constructor
  · suffices ∀ t : Z, ∀ x ∈ I, ∀ y ∈ I, score D I R x = t → score D I R y = t →
        Twins I R x y from fun e => this _ _ a _ b e rfl
    intro t
    induction t using ZFSet.mem_wf.induction with
    | h t ih =>
      intro x u y v s e z j
      have move (p q : Z) (i : p ∈ I) (k : q ∈ I) (l : score D I R p = t)
          (r : score D I R q = t) (w : pair p z ∈ R) : pair q z ∈ R := by
        have m : score D I R z ∈ t := l ▸ (g.members _ i _).mpr ⟨_,j,w,rfl⟩
        obtain ⟨b,h,d,f⟩ := (g.members _ k _).mp (show score D I R z ∈ score D I R q by rwa [r])
        exact (re.incoming h j k (ih _ m _ h _ j f rfl)).mp d
      exact ⟨move _ _ u v s e,move _ _ v u e s⟩
  intro u
  apply ZFSet.ext
  intro z
  rw [g.members _ a,g.members _ b]
  apply exists_congr
  intro k
  apply and_congr_right
  intro i
  rw [u _ i]

theorem member (a : x ∈ I) (b : y ∈ I) :
    score D I R y ∈ score D I R x ↔ pair x y ∈ R := by
  rw [re.result.members _ a]
  constructor
  · rintro ⟨u,v,h,w⟩
    exact (re.incoming v b a ((re.same_image v b).mp w)).mp h
  exact fun t => ⟨_,b,t,rfl⟩

theorem coincide (a : p ∈ A) (s : occurs I R p) (h : x ∈ region p) (k : y ∈ region p) :
    location D p x = location D p y ↔ score D I R x = score D I R y :=
  (re.twin_iff a s h k).symm.trans (re.same_image (s.1 h) (s.1 k)).symm

theorem contain (a : p ∈ A) (s : occurs I R p) (h : x ∈ region p) (k : y ∈ region p) :
    location D p y ∈ location D p x ↔ score D I R y ∈ score D I R x :=
  ((re.diagrams.sound _ a).2 _ h _ k).symm.trans
    ((s.2 _ h _ k).symm.trans (re.member (s.1 h) (s.1 k)).symm)
end Realizes

end
end VerificationMaster.Goldberg
