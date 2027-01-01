import SieveInventory
import TransportPair
import ExteriorHigh.HighStatement

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


open Descriptive Foundations ExteriorHigh
variable {K : Z} {χ : Ord}

theorem fin_iff (m : ModelsZF W) :
    Sieve.finiteLength (Sieve.inside W) i ↔ i ∈ omegaZ := by
  constructor
  · rintro ⟨_,h,t⟩
    exact (omega_iff.mp h).2 ▸ t
  · exact fun t => ⟨_,omega_iff.mpr ⟨m.omega_mem,rfl⟩,t⟩

theorem restrict_pos (m : ModelsZF W) (hx : X ∈ W) (l : List (Letter X))
    {k : ℕ} (le : k ≤ l.length) :
    Sieve.restricts (Sieve.inside W) (posZ l) (natZ k) A ↔ A = posZ (l.take k) := by
  have h : Sieve.restricts (Sieve.inside W) (posZ l) (natZ k) (posZ (l.take k)) := by
    have g : IsFunc (natZ k) X (posZ (l.take k)) := by
      simpa only [List.length_take,min_eq_left le] using posZ_isFunc (l.take k)
    refine ⟨((maps_iff (M := Sieve.inside W)).mpr ⟨posZ_internal m hx _,g⟩).1,?_⟩
    intro j hj y
    obtain ⟨i,u,rfl⟩ := natZ_cases hj
    have t := u.trans_le le
    simp [at_iff,posZ_iff,u,t,List.getElem_take]
  refine ⟨fun g => ?_,by rintro rfl; exact h⟩
  ext p
  constructor
  · intro hp
    obtain ⟨j,y,hj,e⟩ := g.1.2.1 p hp
    rw [pair_iff.mp e] at hp ⊢
    exact at_iff.mp ((h.2 j hj y).mpr ((g.2 j hj y).mp (at_iff.mpr hp)))
  · intro hp
    obtain ⟨j,y,hj,e⟩ := h.1.2.1 p hp
    rw [pair_iff.mp e] at hp ⊢
    exact at_iff.mp ((g.2 j hj y).mpr ((h.2 j hj y).mp (at_iff.mpr hp)))

theorem tree_in (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W)
    {t : tree (Letter X × Letter Y)} (ht : treeZ t ∈ W) :
    Sieve.tree (Sieve.inside W) X Y (treeZ t) := by
  refine ⟨ht,?_,?_⟩
  · intro p a
    obtain ⟨⟨l,_⟩,rfl⟩ := mem_range.mp a
    exact ⟨_,_,_,(fin_iff m).mpr (natZ_in_omega _),maps_iff.mpr ⟨posZ_internal m hx _,(node l).1⟩,
      maps_iff.mpr ⟨posZ_internal m hy _,(node l).2⟩,pair_iff.mpr rfl⟩
  · intro i j s r a b f p v u w
    obtain ⟨⟨l,hl⟩,e⟩ := mem_range.mp (at_iff.mp p)
    change nodeZ l = pair s r at e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain rfl := length_of (maps_iff.mp f).2
    rw [List.length_map] at v
    obtain ⟨k,hk,rfl⟩ := natZ_cases v
    obtain rfl := (restrict_pos m hx _ (by simpa only [List.length_map] using hk.le)).mp u
    obtain rfl := (restrict_pos m hy _ (by simpa only [List.length_map] using hk.le)).mp w
    apply at_iff.mpr
    simpa only [nodeZ,List.map_take] using
      (mem_treeZ t (l.take k)).mpr (Descriptive.Tree.mem_of_prefix (l.take_prefix k) hl)

theorem path_iff (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W)
    (t : tree (Letter X × Letter Y)) (z : Play (Letter X)) :
    Sieve.projectsTree (Sieve.inside W) Y (treeZ t) (playZ z) ↔
      UniversalDet.Projects t (Tracks W Y) z := by
  have e (u : Play (Letter Y)) (n : ℕ) :
      Sieve.node (treeZ t) (posZ (prefixAt z n)) (posZ (prefixAt u n)) ↔
      prefixAt (fun i => (z i,u i)) n ∈ t := by
    rw [Sieve.node,at_iff,←mem_treeZ]
    simp [nodeZ,prefixAt,List.map_ofFn,Function.comp_def]
  constructor
  · rintro ⟨y,g,p⟩
    obtain ⟨hw,u,rfl⟩ := (play_iff m).mp g
    refine ⟨u,hw,fun n => ?_⟩
    obtain ⟨s,r,a,b,k⟩ := p _ ((fin_iff m).mpr (natZ_in_omega n))
    obtain rfl := (restrict_play m hx z n).mp a
    obtain rfl := (restrict_play m hy u n).mp b
    exact (e u n).mp k
  · rintro ⟨u,hw,p⟩
    refine ⟨_,(play_iff m).mpr ⟨hw,u,rfl⟩,?_⟩
    intro i h
    obtain ⟨n,rfl⟩ := omegaZ_cases ((fin_iff m).mp h)
    exact ⟨_,_,(restrict_play m hx z n).mpr rfl,(restrict_play m hy u n).mpr rfl,(e u n).mpr (p n)⟩


end
end SieveTransport
