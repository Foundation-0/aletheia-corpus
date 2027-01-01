import Goldberg.SmallReals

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

theorem DecideOn.equiv (m : ModelsZF D) (p : DecideOn D A₀ p₀) (q : DecideOn D A₀ q₀) :
    DecideOn D A₀ fun x => p₀ x ↔ q₀ x :=
  ((p.imp m q).and m (q.imp m p)).iff fun _ _ _ => iff_iff_implies_and_implies.symm

theorem Accessible.subnatural (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (v : Accessible D (hereditary D) F) (a : Positive D A₀) (s : ContinuousAt D A₀ f) :
    DecideOn D A₀ fun x => ev F (f x) ⊆ omegaZ := by
  obtain ⟨b,j,y⟩ := im_iff.mp (v.covers.2.2 (omega_object m))
  have t : DecideOn D A₀ fun x =>
      ∀ z ∈ hereditary D, z ∈ ev F (f x) → z ∈ ev F b := by
    apply forall_cover m dc ad v.covers
    have e := extend_pos m a
    exact (Cross.pull (p₂ := fun x y => ev F x ∈ ev F y) m v.mem e (param_cont m)
      (s.shift m)).imp m (Cross.pull (p₂ := fun x y => ev F x ∈ ev F y)
        m v.mem e (param_cont m) (constant_real j))
  apply t.iff
  intro x i e
  rw [y]
  have b' := objects_trans m m.omega_mem _ (value v.covers.2.1 (s.2.1 _ i e))
  exact ⟨fun w _ c => w _ (b' c) c,fun w _ _ c => w c⟩

theorem Accessible.literal (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (v : Accessible D (hereditary D) F)
    (a : Positive D A₀) (s : ContinuousAt D A₀ f) (u : ContinuousAt D A₀ g) :
    DecideOn D A₀ fun x => ev F (f x) = g x := by
  obtain ⟨W,w,l,t⟩ := read_naturals m dc v
  have q : DecideOn D A₀ fun x => ∀ i ∈ omegaZ, i ∈ ev F (f x) ↔ i ∈ g x := by
    apply num_all m dc ad a
    have b := nonzero_index m a
    have j := index_nat (A₀ := A₀) m
    apply DecideOn.equiv m _ (read_digit m b (u.up m) j)
    apply (Cross.pull (p₂ := fun x y => ev F x ∈ ev F y)
      m v.mem b (j.lookup m w l) (s.up m)).iff
    intro x i e
    rw [t _ (j.2.1 _ i e)]
  apply ((v.subnatural m dc ad a s).and m q).iff
  intro x i e
  have b := (mem_powers.mp (u.2.1 _ i e)).2
  constructor
  · rintro ⟨r,k⟩
    ext z
    exact ⟨fun c => (k _ (r c)).mp c,fun c => (k _ (b c)).mpr c⟩
  intro t
  rw [t]
  exact ⟨b,fun _ _ => Iff.rfl⟩

end
end VerificationMaster.Goldberg
