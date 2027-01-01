import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Lattice.Clusters.ClusterDisjoint
import Ising.Shared.Lattice.Clusters.ClusterDegree

/-!
# A bond set with nonzero cluster weight has bounded extent
-/

namespace Ising3D

/-- The formal logarithm of the empty bond set is `0`. -/
theorem logSeries_empty : logSeries ∅ = 0 := by
  have h := logSeries_union ∅ ∅ (by simp [SiteDisjoint, sitesOf])
  rw [Finset.union_empty] at h
  exact left_eq_add.mp h

/-- The cluster weight of the empty bond set is `0`. -/
theorem clusterWeight_empty : clusterWeight ∅ = 0 := by
  simp [clusterWeight, logSeries_empty]

/-- The `d`-coordinate of the second endpoint of a bond `b` is `b.1 d + [b.2 = d]`. -/
theorem add_unitVec_apply (b : Bond) (d : Fin 3) :
    (b.1 + unitVec b.2) d = b.1 d + if b.2 = d then 1 else 0 := by
  simp [unitVec, Pi.single_apply, eq_comm]

/-- Slab argument: if `clusterWeight G ≠ 0` and two sites of `G` have `d`-coordinates on either
side of the level `c + 1/2`, then `G` has a bond in direction `d` with base at level `c`. -/
theorem exists_crossing_bond {G : Finset Bond} (hG : clusterWeight G ≠ 0) (d : Fin 3)
    {x y : Site} (hx : x ∈ sitesOf G) (hy : y ∈ sitesOf G) {c : ℤ} (hxc : x d ≤ c)
    (hcy : c < y d) : ∃ b ∈ G, b.2 = d ∧ b.1 d = c := by
  by_contra hno
  push Not at hno
  apply hG
  rw [← Finset.filter_union_filter_not_eq (fun b : Bond ↦ b.1 d ≤ c) G]
  apply clusterWeight_union_eq_zero
  · rw [SiteDisjoint, Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [sitesOf, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hz₁ hz₂
    have h₁ : z d ≤ c := by
      rcases hz₁ with ⟨b, ⟨hb, hbc⟩, rfl⟩ | ⟨b, ⟨hb, hbc⟩, rfl⟩
      · exact hbc
      · rw [add_unitVec_apply]
        split_ifs with he
        · have := hno b hb he
          omega
        · omega
    have h₂ : c < z d := by
      rcases hz₂ with ⟨b, ⟨hb, hbc⟩, rfl⟩ | ⟨b, ⟨hb, hbc⟩, rfl⟩
      · omega
      · rw [add_unitVec_apply]
        split_ifs <;> omega
    omega
  · simp only [sitesOf, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨b, Finset.mem_filter.mpr ⟨hb, hxc⟩⟩
    · refine ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩⟩
      rw [add_unitVec_apply] at hxc
      split_ifs at hxc <;> omega
  · simp only [sitesOf, Finset.mem_union, Finset.mem_image] at hy
    rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨b, Finset.mem_filter.mpr ⟨hb, by omega⟩⟩
    · refine ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩⟩
      rw [add_unitVec_apply] at hcy
      split_ifs at hcy with he
      · have := hno b hb he
        omega
      · omega

/-- If `clusterWeight G ≠ 0`, the `d`-coordinates of two sites of `G` differ by at most the
number of bonds of `G` in direction `d`. -/
theorem sub_le_dirCount {G : Finset Bond} (hG : clusterWeight G ≠ 0) (d : Fin 3) {x y : Site}
    (hx : x ∈ sitesOf G) (hy : y ∈ sitesOf G) : y d - x d ≤ dirCount G d := by
  have hsub : Finset.Ico (x d) (y d) ⊆ (G.filter fun b ↦ b.2 = d).image fun b ↦ b.1 d := by
    intro c hc
    rw [Finset.mem_Ico] at hc
    obtain ⟨b, hb, hbd, hbc⟩ := exists_crossing_bond hG d hx hy hc.1 hc.2
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbd⟩, hbc⟩
  have h₁ := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Int.card_Ico] at h₁
  rw [dirCount]
  omega

/-- If the coefficient of `q^a u^b v^c` in `clusterWeight G` is nonzero, then any two sites of
`G` differ by at most `2 (a + b + c)` in each coordinate. -/
theorem clusterWeight_extent (G : Finset Bond) (m : Fin 3 →₀ ℕ)
    (h : MvPowerSeries.coeff m (clusterWeight G) ≠ 0) (d : Fin 3) (x y : Site)
    (hx : x ∈ sitesOf G) (hy : y ∈ sitesOf G) : |x d - y d| ≤ 2 * (m.degree : ℤ) := by
  have hG : clusterWeight G ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
  have hcard : G.card ≤ 2 * m.degree := by
    by_contra hlt
    exact h (coeff_clusterWeight_eq_zero_of_card G m (not_le.mp hlt))
  have hdir : dirCount G d ≤ G.card := Finset.card_filter_le _ _
  have k₁ := sub_le_dirCount hG d hx hy
  have k₂ := sub_le_dirCount hG d hy hx
  rw [abs_le]
  constructor <;> omega

end Ising3D
