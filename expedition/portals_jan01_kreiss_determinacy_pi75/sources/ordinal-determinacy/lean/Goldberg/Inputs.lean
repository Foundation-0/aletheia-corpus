import Goldberg.Literal

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

def InputAt (D F : Z) (A : Z → Prop) (f : Z → Z) :=
  ContinuousAt D A f ∨ ∃ g, ContinuousAt D A g ∧ ∀ x, f x = ev F (g x)

theorem InputAt.shift (m : ModelsZF D) (h : InputAt D F A₀ f) :
    InputAt D F (extend D A₀) (fun x => f (arg D x)) := by
  rcases h with h|⟨g,v,e⟩
  · exact .inl (h.shift m)
  exact .inr ⟨_,v.shift m,fun _ => e _⟩

theorem InputAt.in_hc (m : ModelsZF D) (t : Accessible D (hereditary D) F)
    (h : InputAt D F A₀ f) (b : x ∈ Cantor D) (s : A₀ x) :
    f x ∈ hereditary D := by
  rcases h with h|⟨g,v,e⟩
  · exact real_object m (h.2.1 _ b s)
  rw [e]
  exact value t.covers.2.1 (v.2.1 _ b s)

theorem InputAt.coded (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (t : Accessible D (hereditary D) F) (a : Positive D A₀)
    (h : InputAt D F A₀ f) (s : ContinuousAt D A₀ g) :
    DecideOn D A₀ fun x => ev F (g x) = f x := by
  rcases h with h|⟨q,v,e⟩
  · exact t.literal m dc ad a s h
  rw [funext e]
  exact Cross.pull (p₂ := fun x y => ev F x = ev F y) m t.eq a s v

theorem InputAt.binary (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (t : Accessible D (hereditary D) F) (a : Positive D A₀)
    (r : InputAt D F A₀ f) (s : InputAt D F A₀ g)
    (p : Cross D fun x y => p₂ (ev F x) (ev F y)) :
    DecideOn D A₀ fun x => p₂ (f x) (g x) := by
  have b : DecideOn D A₀ fun x => ∃ i ∈ Cantor D, ∃ j ∈ Cantor D,
      ev F i = f x ∧ ev F j = g x ∧ p₂ (ev F i) (ev F j) := by
    apply decide_some m dc ad
    apply decide_some m dc ad
    have q := extend_pos m (extend_pos m a)
    have i := (param_cont (A₀ := extend D A₀) m).shift m
    have j := param_cont (A₀ := extend D (extend D A₀)) m
    exact (((r.shift m).shift m).coded m dc ad t q i).and m
      ((((s.shift m).shift m).coded m dc ad t q j).and m
        (Cross.pull (p₂ := fun x y => p₂ (ev F x) (ev F y)) m p q i j))
  apply b.iff
  intro x j k
  constructor
  · rintro ⟨_,_,_,_,i,h,u⟩
    rwa [i,h] at u
  obtain ⟨_,i,h⟩ := im_iff.mp (t.covers.2.2 (r.in_hc m t j k))
  obtain ⟨_,l,v⟩ := im_iff.mp (t.covers.2.2 (s.in_hc m t j k))
  exact fun p => ⟨_,i,_,l,h,v,by rwa [h,v]⟩

end
end VerificationMaster.Goldberg
