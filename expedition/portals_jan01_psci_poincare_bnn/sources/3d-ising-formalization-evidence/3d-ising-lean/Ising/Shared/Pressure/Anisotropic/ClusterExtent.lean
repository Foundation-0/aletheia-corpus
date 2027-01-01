import Ising.Shared.Pressure.Anisotropic.ClusterDisjoint
import Ising.Shared.Pressure.Anisotropic.ClusterDegree

/-!
# Extent bound for anisotropic lattice-gas clusters

Anisotropic twin of `GasClusterExtent.lean` (module ANISO, stage B10): if the coefficient of
`zⁿ` of the cluster weight of `T` is nonzero, any two sites of `T` differ by less than `n` in
each coordinate (`anisoBS_clusterWeight_extent`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- Slab argument for anisotropic clusters: if the cluster weight of `T` is nonzero and two
sites of `T` lie on either side of the level `c + 1/2` in direction `d`, then some site of `T`
lies at level `c` in direction `d`. -/
theorem anisoBS_exists_mem_cluster_level {Λ : Finset Site} {K : Fin 3 → ℝ} {T : Finset Site}
    (hT : anisoBS_clusterWeight Λ K T ≠ 0) (d : Fin 3) {u w : Site} (hu : u ∈ T) (hw : w ∈ T)
    {c : ℤ} (huc : u d ≤ c) (hcw : c < w d) : ∃ z ∈ T, z d = c := by
  by_contra hno
  push Not at hno
  have hstep : ∀ (z : Site) (e : Fin 3),
      (z + unitVec e) d = z d + if e = d then 1 else 0 := fun z e ↦ by
    simp [unitVec, Pi.single_apply, eq_comm]
  apply hT
  rw [← Finset.filter_union_filter_not_eq (fun z : Site ↦ z d ≤ c) T]
  apply anisoBS_clusterWeight_union_eq_zero
  · exact ⟨u, Finset.mem_filter.mpr ⟨hu, huc⟩⟩
  · exact ⟨w, Finset.mem_filter.mpr ⟨hw, not_le.mpr hcw⟩⟩
  · exact Finset.disjoint_filter_filter_not T T _
  · intro b _
    simp only [Finset.mem_filter, hstep]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩
      have := hno b.1 h1
      split_ifs at h4 <;> omega
    · rintro ⟨⟨_, h2⟩, ⟨_, h4⟩⟩
      split_ifs at h4 <;> omega

/-- If the coefficient of `zⁿ` in the anisotropic cluster weight of `T` is nonzero, any two
sites of `T` differ by less than `n` in each coordinate. -/
theorem anisoBS_clusterWeight_extent (Λ : Finset Site) (K : Fin 3 → ℝ) (T : Finset Site)
    (n : ℕ) (h : PowerSeries.coeff n (anisoBS_clusterWeight Λ K T) ≠ 0) (d : Fin 3)
    (x y : Site) (hx : x ∈ T) (hy : y ∈ T) : |x d - y d| < (n : ℤ) := by
  have hT : anisoBS_clusterWeight Λ K T ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
  have hcard : T.card ≤ n := by
    by_contra hlt
    exact h (anisoBS_coeff_clusterWeight_eq_zero_of_card Λ K T n (not_le.mp hlt))
  have key : ∀ u ∈ T, ∀ w ∈ T, w d - u d < n := by
    intro u hu w hw
    have hsub : Finset.Icc (u d) (w d) ⊆ T.image fun z ↦ z d := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      rcases hc.2.lt_or_eq with hlt | heq
      · obtain ⟨z, hz, hzc⟩ := anisoBS_exists_mem_cluster_level hT d hu hw hc.1 hlt
        exact Finset.mem_image.mpr ⟨z, hz, hzc⟩
      · exact Finset.mem_image.mpr ⟨w, hw, heq.symm⟩
    have h₁ := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Int.card_Icc] at h₁
    omega
  have k₁ := key x hx y hy
  have k₂ := key y hy x hx
  rw [abs_lt]
  constructor <;> omega

end Ising3D
