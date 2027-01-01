import Goldberg.SoundPlay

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

theorem markReal (m : ModelsZF D) (p : Pred₂ D p₂) :
    ∃ x ∈ Cantor D, ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, num D i j ∈ x ↔ p₂ i j := by
  obtain ⟨R,r,u,e⟩ := Pullback.coded m m.omega_mem m.omega_mem p
  let f := fun x => num D (left x) (right x)
  have l : Fn D f := by
    have t := table_mem m
    unfold f num left right
    model
  have k (i j) : f (pair i j) = num D i j := by simp only [f,left_pair,right_pair]
  refine ⟨im R f,mem_powers.mpr ⟨im_mem m r l,?_⟩,?_⟩
  · intro _ a
    obtain ⟨a,b,rfl⟩ := im_iff.mp a
    obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp (u b)
    rw [k]
    exact num_mem m i j
  intro i a j b
  constructor
  · intro h
    obtain ⟨z,n,t⟩ := im_iff.mp h
    obtain ⟨_,x,_,y,rfl⟩ := mem_prod.mp (u n)
    rw [k] at t
    obtain ⟨rfl,rfl⟩ := (num_inj m x y a b).mp t
    exact ((e _ _).mp n).2.2
  exact fun h => im_iff.mpr ⟨_,(e _ _).mpr ⟨a,b,h⟩,k i j⟩

theorem Takes.mark (m : ModelsZF D) (x : s ∈ D) (y : t ∈ D) (h : Takes N R s M t) :
    ∃ q ∈ Cantor D, markedCopies D N R M q ∧ flags D q s t := by
  obtain ⟨a,u,g⟩ := markReal m (p₂ := fun i j => ev s j ∈ ev s i) (by model)
  obtain ⟨b,v,k⟩ := markReal m (p₂ := fun i j => ev s i = ev s j) (by model)
  obtain ⟨c,w,l⟩ := markReal m (p₂ := fun i j => ev s i = ev t j) (by model)
  refine ⟨_,CodesAD.triple_old m (mem_powers.mp u).1 (mem_powers.mp v).1 (mem_powers.mp w).1,?_⟩
  obtain ⟨e,f,r⟩ := CodesAD.find_cols m u v w
  rw [markedCopies,flags,e,f,r]
  exact ⟨fun _ i _ j => ⟨(g _ i _ j).mpr ∘ (h.2 _ i _ j).1,
    (k _ i _ j).mpr ∘ h.1 _ i _ j,(l _ i _ j).mpr ∘ (h.2 _ i _ j).2⟩,
    fun _ i _ j => ⟨(g _ i _ j).mp,(k _ i _ j).mp,(l _ i _ j).mp⟩⟩

end
end VerificationMaster.Goldberg
