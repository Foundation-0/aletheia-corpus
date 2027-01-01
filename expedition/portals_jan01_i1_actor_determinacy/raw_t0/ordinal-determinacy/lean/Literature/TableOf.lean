import Literature.Stabilize
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}
namespace Labels


theorem closed_tracks (m : ModelsZF D) (l : L ∈ D) (a : pair B F ∈ table D L C) :
    Tracks D L B F := by
  obtain ⟨j,v⟩ := mem_sep.mp a
  rw [left_pair,right_pair] at v
  obtain ⟨f,r⟩ := maps_iff.mp (pair_mem_prod.mp j).2
  refine ⟨r,?_⟩
  rintro x e z d _ w ⟨n,t⟩ g
  obtain ⟨q,h,s⟩ := sequence m f d l (by
    intro i b
    obtain ⟨u,k,z⟩ := g _ b
    exact ⟨_,k,(stable_iff _ _ _ _).mpr z⟩)
  apply v _ e _ h
  intro k b
  obtain ⟨k,rfl⟩ := omegaZ_cases b
  obtain ⟨i,p⟩ := prefix_bound k (fun j u => j ∈ ev z (natZ u) ↔ j ∈ x) w
  obtain ⟨j,y⟩ := prefix_bound k
    (fun a u => ev (ev F a) (ev z (natZ u)) = ev q a)
    (fun _ a => (stable_iff _ _ _ _).mp (s _ a))
  let N := max n (max i j)
  have u : i ≤ N := Nat.le_trans (Nat.le_max_left _ j) (Nat.le_max_right _ _)
  have v : j ≤ N := Nat.le_trans (Nat.le_max_right i _) (Nat.le_max_right _ _)
  exact ⟨_,t N (Nat.le_max_left _ _),fun _ a => ⟨(p _ u _ a).symm,(y _ v _ a).symm⟩⟩

theorem scales_of (m : ModelsZF D) (u : IsMeasure D I U) (l : L ∈ D)
    (r : Family D L U P) :
    Scales D L (pos D U P) (table D L (pos D U P)) := by
  refine ⟨?_,fun _ _ _ a => closed_tracks m l a⟩
  intro A a
  obtain ⟨B,b,k,f,w⟩ := r _ a
  obtain ⟨_,e⟩ := u.nonempty (mem_sep.mp b).2
  obtain ⟨_,y,_⟩ := im_iff.mp e
  exact ⟨_,b,fun _ z => k z,expand m (mem_sep.mp b).1 w ⟨_,y⟩ b⟩

end Labels

end Fusion

end
end UniversalDet.Literature
