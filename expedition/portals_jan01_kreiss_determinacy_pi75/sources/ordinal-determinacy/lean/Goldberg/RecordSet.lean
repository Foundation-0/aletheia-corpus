import Goldberg.Trial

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

def recordSet (D B u : Z) (f g : Z → Z) :=
  im (strand D B u) (recorded f g)

theorem current_entry (d : Bound D L) (h : MovesOn D L (trial D E f g) B)
    (i : a ∈ strand D B u) :
    Piece (Cantor D) L (recorded f g a) ∧ E u (f (left a)) (g (left a)) ∧
      ConsistentAt (f (left a)) (right a) := by
  obtain ⟨_,_,_,_,l,v⟩ := follow d h i (empty_real d.zf)
  have t := takes_of_markedCopies l.2.2.2.2.2.2.2 v
  refine ⟨t.consistent.piece (h.place (mem_sep.mp i).1).2 l.2.1 l.2.2.1,?_,t.1⟩
  rw [← (mem_sep.mp i).2]
  exact l.2.2.2.1

theorem records_grow (d : Bound D L) (v : Fn D f) (w : Fn D g)
    (h : MovesOn D L (trial D E f g) B) (i : a ∈ strand D B u) :
    Growing D (Cantor D) L (recordSet D B u f g) := by
  have m := d.zf
  have j : u ∈ Cantor D := (mem_sep.mp i).2 ▸
    (show arg D (left a) ∈ Cantor D from col_mem m 1 (h.place (mem_sep.mp i).1).1)
  refine ⟨m,m.power _ m.omega_mem,d.label,d.ord,im_mem m
    (strand_old m (mem_powers.mp h.1).1 j) (recorded_fn m v w),
    ⟨_,im_iff.mpr ⟨_,i,rfl⟩⟩,?_,?_⟩
  · intro _ l
    obtain ⟨_,k,rfl⟩ := im_iff.mp l
    exact (current_entry d h k).1
  intro _ x _ y
  obtain ⟨p,b,rfl⟩ := im_iff.mp x
  obtain ⟨q,c,rfl⟩ := im_iff.mp y
  obtain ⟨r,a',_,_,l,t⟩ := follow d h b (h.place (mem_sep.mp c).1).1
  have e := (current_entry d h c).1.1
  rw [recorded,entry_region] at e
  refine ⟨_,im_iff.mpr ⟨_,a',rfl⟩,
    (takes_of_markedCopies l.2.2.2.2.2.2.2 t).between (current_entry d h a').2.2 l.2.2.2.2.2.2.1,?_⟩
  simp only [recorded,entry_region]
  exact l.2.2.2.2.2.1 e

theorem records_cover (d : Bound D L)
    (h : MovesOn D L (trial D E f g) B) (i : a ∈ strand D B u) :
    ∀ y ∈ Cantor D, ∃ p ∈ recordSet D B u f g, y ∈ region p := by
  intro y j
  have m := d.zf
  have c := CodesAD.links m 0 j (empty_real m)
  obtain ⟨_,l,_,_,s,_⟩ := follow d h i c.1
  refine ⟨_,im_iff.mpr ⟨_,l,rfl⟩,?_⟩
  rw [recorded,entry_region,←c.2.2.1]
  exact s.2.2.2.2.1

end
end VerificationMaster.Goldberg
