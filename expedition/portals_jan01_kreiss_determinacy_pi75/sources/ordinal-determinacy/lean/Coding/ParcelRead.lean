import Coding.ParcelLaw

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s : Z}
set_option maxHeartbeats 2100000


variable {T k : Z}
variable (m : ModelsZF D) (t : Theta D K) (f : pairOp D K K K K F)
    (h : PackedSet D K F X P R T A)

include m t f in
theorem same_source (a : pair x i ∈ F) (b : pair y i ∈ F) : x = y := by
  have p := (pair_spec f).1
  have u := (isFunc_iff.mp p).2.1
  exact (pair_injects m t f).2 _ (pair_mem_prod.mp (p.1 a)).1 _ (pair_mem_prod.mp (p.1 b)).1
    ((ev_eq u a).trans (ev_eq u b).symm)

include m t f h in
theorem tag_read (n : ℕ) (l : j ∈ K) :
    ev F (pair (natZ n) j) ∈ A ↔
      Payload D K F X P R T (natZ 0) (natZ 1) (natZ 2) (natZ 3) (natZ n) j := by
  have k := infinite m t (natZ_in_omega n)
  have r := pair_mem_prod.mpr ⟨k,l⟩
  have p := (pair_spec f).1
  rw [h.2 _ (value p r)]
  constructor
  · rintro ⟨a,_,b,_,⟨z,_,rfl,e⟩,u⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (same_source m t f e (entry p r))
    exact u
  exact fun u => ⟨_,k,_,l,⟨_,m.trans _ (m.product t.1 t.1) r,rfl,entry p r⟩,u⟩

include m t f h in
theorem tag_zero (l : j ∈ K) : ev F (pair (natZ 0) j) ∈ A ↔ j ∈ X := by
  rw [tag_read m t f h 0 l]
  simp [Payload,natZ_inj]

include m t f h in
theorem tag_one (l : j ∈ K) : ev F (pair (natZ 1) j) ∈ A ↔ j ∈ P := by
  rw [tag_read m t f h 1 l]
  simp [Payload,natZ_inj]

include m t f h in
theorem tag_two (e : x ∈ prod K K) : ev F (pair (natZ 2) (ev F x)) ∈ A ↔ x ∈ R := by
  have p := (pair_spec f).1
  rw [tag_read m t f h 2 (value p e)]
  simp [Payload,natZ_inj]
  constructor
  · rintro ⟨y,b,u⟩
    rwa [same_source m t f (entry p e) u]
  exact fun r => ⟨_,r,entry p e⟩

include m t f h in
theorem tag_three (e : z ∈ prod (prod K K) K) :
    ev F (pair (natZ 3) (ev F (pair (ev F (left z)) (right z)))) ∈ A ↔ z ∈ T := by
  have p := (pair_spec f).1
  obtain ⟨q,b,i,l,rfl⟩ := mem_prod.mp e
  have d := value p b
  have u := pair_mem_prod.mpr ⟨d,l⟩
  rw [left_pair,right_pair,tag_read m t f h 3 (value p u)]
  simp [Payload,natZ_inj]
  constructor
  · rintro ⟨a,_,v,_,⟨_,_,rfl,g⟩,x,_,r,y⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (same_source m t f g (entry p u))
    rwa [same_source m t f (entry p b) r]
  have h' := m.product t.1 t.1
  exact fun y => ⟨_,d,_,l,⟨_,m.trans _ h' u,rfl,entry p u⟩,_,m.trans _ h' b,entry p b,y⟩

end
end VerificationMaster.Coding
