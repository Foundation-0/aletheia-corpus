import Goldberg.Positions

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

theorem erasure (d : Bound D L) (t : T ∈ D)
    (e : ∀ x ∈ Cantor D, p₀ x ↔ ∃ t ∈ sequences D L, SuslinSelect.At T x ∅ t) :
    MovesOn D L p₀ (im (survives D L (stamped D L T)) (erase D)) := by
  have m := d.zf
  constructor
  · refine mem_powers.mpr ⟨im_mem m (survives_old m d.label (stamped_old m d.label t))
      (erase_fn m),?_⟩
    intro _ h
    obtain ⟨a,i,rfl⟩ := im_iff.mp h
    exact erase_mem d (mem_sep.mp i).1
  intro _ i z j
  obtain ⟨x,a,rfl⟩ := im_iff.mp i
  obtain ⟨y,b,g⟩ := survives_step _ a _ j
  obtain ⟨u,_,v,k,w⟩ := stamped_mem g
  have h : markBits D y ∈ Cantor D := readBits_mem m (d.one (d.two (d.two v)))
  refine ⟨erase D y,im_iff.mpr ⟨_,b,rfl⟩,markBits D y,h,?_⟩
  simp only [erase,left_pair,right_pair]
  exact ⟨(e _ (tape_real m ((front_scan d).2.1 _ u) j ((front_scan d).2.1 _ v) h)).mpr
    ⟨_,d.two (d.two (d.two v)),w⟩,k⟩

theorem playing (d : Bound D L) (t : T ∈ D)
    (e : ∀ x ∈ Cantor D, p₀ x ↔ ∃ t ∈ sequences D L, SuslinSelect.At T x ∅ t) :
    CanPlay D L p₀ x ↔ ∃ y ∈ survives D L (stamped D L T), x = front D y := by
  constructor
  · rintro ⟨B,h,a,b,rfl⟩
    obtain ⟨v,w⟩ := mem_powers.mp h.1
    obtain ⟨y,u,g⟩ := pulled_onto d w b
    refine ⟨y,survives_greatest (pulled_old d v)
      (fun _ i => (mem_sep.mp i).1) (pulls d e h) u,?_⟩
    rw [← g,erase,left_pair]
  rintro ⟨y,i,rfl⟩
  exact ⟨_,erasure d t e,erase D y,im_iff.mpr ⟨_,i,rfl⟩,left_pair⟩

theorem mixed_game (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : Positive D p₀) :
    ∃ K, Bound D K ∧ ∀ L, Bound D L → K ⊆ L → Positive D (CanPlay D L p₀) := by
  obtain ⟨K,k,h⟩ := Project.bound m p
  refine ⟨K,k,?_⟩
  intro L d s
  obtain ⟨T,c,e⟩ := raise_labels h d s
  exact (observed_set d dc ad (stamped_old m d.label c.old) (stamped_closed d dc c)
    (front_scan d)).iff fun _ _ => (playing d c.old (fun _ i => e _ i _ (empty_real m))).symm

end
end VerificationMaster.Goldberg
