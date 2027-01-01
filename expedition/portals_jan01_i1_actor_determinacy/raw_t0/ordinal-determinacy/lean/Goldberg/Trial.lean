import Goldberg.Copies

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
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}

def LegalMove (D : Z) (E : Z → Z → Z → Prop) (f g : Z → Z) (x z y q : Z) :=
  arg D x = arg D y ∧
  roster (f x) ⊆ Cantor D ∧ g x ⊆ prod (roster (f x)) (roster (f x)) ∧
  E (arg D x) (f x) (g x) ∧
  arg D z ∈ roster (f y) ∧
  (roster (f z) ⊆ Cantor D → roster (f z) ⊆ roster (f y)) ∧
  Preserves (f x) (g x) (f y) (g y) ∧ markedCopies D (f x) (g x) (f y) q

def trial (D : Z) (E : Z → Z → Z → Prop) (f g : Z → Z) (a : Z) :=
  let u := tapeFields D a
  LegalMove D E f g (u (false,false)) (u (false,true)) (u (true,false)) (u (true,true))

theorem trial_iff (m : ModelsZF D) (a : x ∈ Cantor D) (b : z ∈ Cantor D)
    (c : y ∈ Cantor D) (d : q ∈ Cantor D) :
    trial D E f g (tape D x z y q) ↔ LegalMove D E f g x z y q := by
  unfold trial
  rw [tapeFields_tape m a b c d]
  rfl

theorem MovesOn.place (v : MovesOn D L p₀ B) (h : a ∈ B) :
    left a ∈ Cantor D ∧ right a ∈ sequences D L := by
  obtain ⟨_,b,_,c,rfl⟩ := mem_prod.mp ((mem_powers.mp v.1).2 h)
  rw [left_pair,right_pair]; exact ⟨b,c⟩

def strand (D B u : Z) := B.sep fun a => arg D (left a) = u

theorem strand_old (m : ModelsZF D) (b : B ∈ D) (h : u ∈ Cantor D) :
    strand D B u ∈ D := by
  have j := (mem_powers.mp h).1
  have l := (arg_cont (A₀ := fun _ => True) m).1
  apply Rel.sep m b
  unfold left
  model

theorem follow (d : Bound D L) (h : MovesOn D L (trial D E f g) B)
    (a' : a ∈ strand D B u) (z' : z ∈ Cantor D) :
    ∃ b ∈ strand D B u, ∃ q ∈ Cantor D,
      LegalMove D E f g (left a) z (left b) q ∧ flags D q (right a) (right b) := by
  obtain ⟨i,j⟩ := mem_sep.mp a'
  obtain ⟨b,k,q,r,t,v⟩ := h.2 _ i _ z'
  have l := (trial_iff d.zf (h.place i).1 z' (h.place k).1 r).mp t
  exact ⟨_,mem_sep.mpr ⟨k,l.1.symm.trans j⟩,_,r,l,v⟩

end
end VerificationMaster.Goldberg
