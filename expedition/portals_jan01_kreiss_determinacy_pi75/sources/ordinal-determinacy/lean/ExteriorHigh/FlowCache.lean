import ExteriorHigh.FlowTower
import ExteriorHigh.HighStatement
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}


def Cell (M d n h p : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, d = pair a b ∧ b = pair n h ∧
    ∃ c ∈ M, ∃ e ∈ M, a = pair c e ∧
    ∃ f ∈ M, ∃ g ∈ M, e = pair f g ∧ ∃ w ∈ M, g = pair p w

def Recorded (M h i j : Z) :=
  ∃ p ∈ M, pair i p ∈ h ∧
    ∃ a ∈ M, ∃ b ∈ M, p = pair a b ∧
    ∃ c ∈ M, ∃ d ∈ M, b = pair c d ∧ ∃ y ∈ M, d = pair y j

variable {b p h : Z} {c : State}

theorem cell (m : ModelsZF M) (d : c.pack ∈ M) :
    Cell M c.pack (natZ c.n) c.cache c.s.p := by
  have t := m.trans
  have a := fst_in t d
  have e := snd_in t a
  exact ⟨_,a,_,snd_in t d,rfl,rfl,_,fst_in t a,_,e,rfl,_,fst_in t e,_,snd_in t e,rfl,
    _,snd_in t (snd_in t e),rfl⟩

theorem cell_eq (d : Cell M c.pack b h p) :
    b = natZ c.n ∧ h = c.cache ∧ p = c.s.p := by
  obtain ⟨_,_,_,_,e,f,_,_,_,_,g,_,_,_,_,h,_,_,k⟩ := d
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp g
  obtain ⟨rfl,rfl⟩ := pair_inj.mp h
  exact ⟨(pair_inj.mp f).1.symm,(pair_inj.mp f).2.symm,(pair_inj.mp k).1.symm⟩

theorem recorded (m : ModelsZF M) (a : Sound M P X c) (d : c.pack ∈ M) (i : ℕ) (l : i < c.n) :
    Recorded M c.cache (natZ i) (c.past i).G := by
  have t := m.trans
  have y := a.save _ l
  have b := snd_in t (t _ (snd_in t (snd_in t d)) y)
  have u := snd_in t b
  exact ⟨_,b,y,_,fst_in t b,_,u,rfl,_,fst_in t u,_,snd_in t u,rfl,_,fst_in t (snd_in t u),rfl⟩

theorem recorded_eq (a : Sound M P X c) (l : n < c.n) (d : Recorded M c.cache (natZ n) p) :
    p = (c.past n).G := by
  obtain ⟨b,_,y,_,_,_,_,e,_,_,_,_,f,_,_,g⟩ := d
  rw [a.unique y (a.save _ l)] at e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp f
  exact (pair_inj.mp g).2.symm

namespace Walk
variable {s : Frame} (r : Walk M P X s)

theorem packed (l : List (Letter X)) : (r.c l).pack ∈ M := by
  obtain ⟨S,h,a⟩ := r.log
  exact snd_in r.base.outer.1.trans (r.base.outer.1.trans _ h ((a l _).mpr rfl))

theorem history (l : List (Letter X)) (i : ℕ) (hi : i < l.length) :
    ((r.c l).past i).G = graphOn (r.dest (l.take i)) (r.t (l.take i) l[i]).j := by
  induction l using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton l y ih =>
    obtain ⟨q,b,_,e⟩ := r.next l y
    rw [e]
    rcases (show i ≤ l.length by simp at hi;omega).eq_or_lt with eq|lt
    · subst i
      rw [List.take_left,List.getElem_append_right le_rfl]
      conv_lhs => rw [← r.length l, State.last]
      simp [dest,Round.past]
    rw [State.old _ _ _ _ (by rw [r.length];exact lt),List.take_append_of_le_length lt.le,
      List.getElem_append_left lt]
    exact ih lt
end Walk

end
end UniversalDet.ExteriorHigh.Flow
