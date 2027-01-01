import Goldberg.SmallObjects

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def Bisim (I R S B : Z) := EmbedsDown I R S B ∧
  ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ B →
    ∀ v ∈ I, pair y v ∈ S → ∃ u ∈ I, pair x u ∈ R ∧ pair u v ∈ B

def SameSet (D I R S x y : Z) :=
  ∃ B ∈ powers D (prod I I), Bisim I R S B ∧ pair x y ∈ B

theorem bisim_sound (r : interpreted D I R) (s : interpreted D I S)
    (l : Bisim I R S B) (u : x ∈ I) (v : y ∈ I) (e : pair x y ∈ B) :
    score D I R x = score D I S y := by
  suffices ∀ z : Z, ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ B → score D I R x = z → z = score D I S y
    from this _ _ u _ v e rfl
  intro z
  induction z using ZFSet.mem_wf.induction with
  | h z ih =>
    intro x a y b w j
    subst z
    apply ZFSet.ext
    intro t
    constructor
    · intro k
      obtain ⟨i,g,h,rfl⟩ := (r.members _ a _).mp k
      obtain ⟨v,f,t,c⟩ := l.1 _ a _ b w _ g h
      exact (s.members _ b _).mpr ⟨_,f,t,(ih _ k _ g _ f c rfl).symm⟩
    intro k
    obtain ⟨v,f,t,rfl⟩ := (s.members _ b _).mp k
    obtain ⟨i,g,h,c⟩ := l.2 _ a _ b w _ f t
    have d := (r.members _ a _).mpr ⟨_,g,h,rfl⟩
    exact (ih _ d _ g _ f c rfl) ▸ d

theorem same_set (m : ModelsZF D) (i : I ∈ D) (p : R ∈ D) (q : S ∈ D)
    (r : interpreted D I R) (s : interpreted D I S) (u : x ∈ I) (v : y ∈ I) :
    score D I R x = score D I S y ↔ SameSet D I R S x y := by
  refine ⟨?_,fun ⟨_,_,b,e⟩ => bisim_sound r s b u v e⟩
  intro e
  have f := score_fn m i p
  have g := score_fn m i q
  obtain ⟨B,b,a,w⟩ := Pullback.coded m i i
    (p := fun x y => score D I R x = score D I S y) (by
      unfold Pred₂
      generalize score D I R = r' at f ⊢
      generalize score D I S = s' at g ⊢
      repeat' first | apply f.use | apply g.use | modelStep)
  refine ⟨_,mem_powers.mpr ⟨b,a⟩,⟨?_,?_⟩,(w _ _).mpr ⟨u,v,e⟩⟩
  · intro x h y j k z l m
    have d := (r.members _ h _).mpr ⟨_,l,m,rfl⟩
    rw [((w _ _).mp k).2.2] at d
    obtain ⟨_,u,t,p⟩ := (s.members _ j _).mp d
    exact ⟨_,u,t,(w _ _).mpr ⟨l,u,p.symm⟩⟩
  intro x h y j k z l m
  have d := (s.members _ j _).mpr ⟨_,l,m,rfl⟩
  rw [←((w _ _).mp k).2.2] at d
  obtain ⟨_,u,t,p⟩ := (r.members _ h _).mp d
  exact ⟨_,u,t,(w _ _).mpr ⟨u,l,p⟩⟩

end
end VerificationMaster.Goldberg
