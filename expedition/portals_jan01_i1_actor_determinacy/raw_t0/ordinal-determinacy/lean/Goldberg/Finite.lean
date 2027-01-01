import Goldberg.Stair

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Propagation Pullback.CutTree
variable {n : ℕ}

def omegaLimit (D : Z) := ⋃₀ (ZFSet.range (aleph D))

theorem limit_old (m : ModelsZF D) : omegaLimit D ∈ D := by
  obtain ⟨f,h,v⟩ := aleph_fn m
  have e : ZFSet.range (aleph D) = im omegaZ f := by
    ext z
    rw [ZFSet.mem_range,im_iff]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_,natZ_in_omega n,v n⟩
    rintro ⟨i,j,rfl⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases j
    exact ⟨n,(v n).symm⟩
  have o := im_mem m m.omega_mem h
  rw [omegaLimit,e]
  exact (show Fn D (fun x => ⋃₀ x) by model).val o

theorem limit_ord (m : ModelsZF D) : (omegaLimit D).IsOrdinal := by
  apply union_ord
  intro x b
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp b
  exact aleph_ord m n

theorem in_limit : I ∈ omegaLimit D ↔ ∃ n, I ∈ aleph D n := by
  rw [omegaLimit,mem_sUnion]
  constructor
  · rintro ⟨_,j,t⟩
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp j
    exact ⟨_,t⟩
  exact fun ⟨n,t⟩ => ⟨_,ZFSet.mem_range.mpr ⟨n,rfl⟩,t⟩

theorem aleph_base (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (n : ℕ) :
    (∀ U V, IsMeasure D (aleph D (n+1)) U → IsMeasure D (aleph D (n+1)) V →
      ProductTest D (aleph D (n+1)) (aleph D (n+1)) U V) ∧
    TA.Square.UAAt D (aleph D (n+1)) := by
  have m := lr.1.1
  obtain ⟨_,q⟩ := aleph_ranked m (Sample.dependent w lr) ad (n+1)
  exact base_ranked w lr ad (aleph_old m _) (aleph_ord m _) (aleph_initial m n) q

theorem below_limit (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    (∀ I ∈ omegaLimit D, TA.Square.UAAt D I) ∧
    (∀ I ∈ omegaLimit D, ∀ J ∈ omegaLimit D, ∀ U V, IsMeasure D I U → IsMeasure D J V →
      ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V) := by
  have m := lr.1.1
  constructor
  · intro I i
    obtain ⟨n,j⟩ := in_limit.mp i
    exact Propagation.restrict m (aleph_old m _) (m.trans _ (aleph_old m _) j)
      ((next_aleph m (n+1)).2.2 _ (aleph_increasing m (show n ≤ n+1+1 by omega) j)) (aleph_base w lr ad n).2
  intro I i J j U V u v
  obtain ⟨n,b⟩ := in_limit.mp i
  obtain ⟨l,c⟩ := in_limit.mp j
  let k := max n l
  have h := (next_aleph m (k+1)).2.2
  exact CommonBase.lift m (aleph_old m _) (aleph_base w lr ad k).1 u v
    ⟨_,u.unit,h _ (aleph_increasing m (show n ≤ k+1+1 by unfold k; omega) b)⟩
    ⟨_,v.unit,h _ (aleph_increasing m (show l ≤ k+1+1 by unfold k; omega) c)⟩

end
end VerificationMaster.Goldberg
