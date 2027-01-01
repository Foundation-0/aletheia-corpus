import Goldberg.Mixed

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

variable {n : Z} {s : ℕ → Z}

theorem data_mem (a : x ∈ sequences D L) (b : DataLim s x)
    (v : Soon fun j => s j ∈ sequences D K) : x ∈ sequences D K := by
  obtain ⟨u,h,r⟩ := stream.mp a
  apply stream.mpr
  refine ⟨u,?_,r⟩
  intro z t
  obtain ⟨i,j,w,_,rfl⟩ := mem_prod.mp (h t)
  obtain ⟨p,k,e⟩ := (v.both (b _ j)).some
  have l := value (stream.mp k).2 j
  have e' := ev_eq (isFunc_iff.mp (stream.mp a).2).2.1 t
  rw [e,e'] at l
  exact pair_mem_prod.mpr ⟨j,l⟩

theorem data_prefix (m : ModelsZF D) (b : DataLim s x) (q : n ∈ omegaZ) :
    Soon fun j => SameTo n x (s j) :=
  Soon.finite (p := fun i j => ev x i = ev (s j) i) q
    (fun _ e => (b _ ((natural_bound m).ord.mem_trans e q)).map fun _ h => h.symm)

theorem clusters_lim {t : ℕ → Z} (m : ModelsZF D) (b : DataLim s x) (q : DataLim t y)
    (v : Soon fun j => Clusters A F (s j) (t j)) : Clusters A F x y := by
  intro n j
  obtain ⟨_,⟨c,p⟩,l⟩ := ((v.both (data_prefix m b j)).both (data_prefix m q j)).some
  obtain ⟨_,a,u,w⟩ := c _ j
  exact ⟨_,a,fun _ i => (p _ i).trans (u _ i),fun _ i => (l _ i).trans (w _ i)⟩

theorem next_bound (d : Bound D L) (a : K ∈ D) (o : K.IsOrdinal) :
    ∃ J, Bound D J ∧ L ⊆ J ∧ K ⊆ J := by
  by_cases h : L ∈ K
  · have v := o.subset_of_mem h
    exact ⟨K,⟨d.zf,a,o,fun _ j => v (d.omega j)⟩,v,fun _ j => j⟩
  exact ⟨_,d,fun _ j => j,(d.ord.notMem_iff_subset o).mp h⟩

end
end VerificationMaster.Goldberg
