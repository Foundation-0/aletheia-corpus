import Goldberg.Synchronize

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

variable {f g : ℕ → Z} {i' j' : ℕ}

theorem Between.compat (h : Between p r) (v : Between q r) : Compatible p q :=
  fun _ a b _ c d => (h.2.1 _ a _ c).trans (v.2.1 _ b _ d).symm

theorem Lineage.through (s : Lineage D A f) (e : i' ≤ j') : Between (f i') (f j') := by
  induction e with
  | refl => exact Between.refl _
  | step _ h => exact h.trans (s.2.2 _)

theorem Lineage.on_path (s : Lineage D A f) (gr : Growing D J K A) :
    ∃ B ∈ D, (∀ p, p ∈ B ↔ ∃ n, f n = p) ∧ B ⊆ A ∧ Growing D J K B ∧
    ∀ p ∈ B, ∀ q ∈ B, Compatible p q := by
  obtain ⟨h,u,e⟩ := s.1
  let B := im omegaZ h
  have m := gr.model
  have b : B ∈ D := im_mem m m.omega_mem u
  have v (p) : p ∈ B ↔ ∃ n, f n = p := by
    constructor
    · intro t
      obtain ⟨i,j,rfl⟩ := im_iff.mp t
      obtain ⟨n,rfl⟩ := omegaZ_cases j
      exact ⟨_,(e n).symm⟩
    rintro ⟨n,rfl⟩
    exact im_iff.mpr ⟨_,natZ_in_omega _,e n⟩
  have w : B ⊆ A := by
    intro p t
    obtain ⟨n,rfl⟩ := (v _).mp t
    exact s.2.1 _
  have join (p) (a : p ∈ B) (q) (c : q ∈ B) : ∃ r ∈ B, Between p r ∧ Between q r := by
    obtain ⟨i,rfl⟩ := (v _).mp a
    obtain ⟨j,rfl⟩ := (v _).mp c
    exact ⟨_,(v _).mpr ⟨max i j,rfl⟩,s.through (le_max_left _ _),s.through (le_max_right _ _)⟩
  refine ⟨_,b,v,w,⟨m,gr.ground,gr.height,gr.ord,b,⟨_,(v _).mpr ⟨0,rfl⟩⟩,
    fun _ t => gr.forms _ (w t),?_⟩,?_⟩
  · intro p a q c
    obtain ⟨_,r,t,l⟩ := join p a q c
    exact ⟨_,r,t,l.1⟩
  intro p a q c
  obtain ⟨_,_,t,l⟩ := join p a q c
  exact t.compat l

theorem parallel_regions (v : ∀ p, p ∈ A ↔ ∃ n, f n = p)
    (w : ∀ p, p ∈ B ↔ ∃ n, g n = p)
    (u : ∀ n, region (f n) ⊆ region (g (n+1))) :
    terrain J A ⊆ terrain J B := by
  intro x a
  obtain ⟨b,p,t,e⟩ := mem_sep.mp a
  obtain ⟨n,rfl⟩ := (v _).mp t
  exact mem_sep.mpr ⟨b,_,(w _).mpr ⟨n+1,rfl⟩,u _ e⟩

end
end VerificationMaster.Goldberg
