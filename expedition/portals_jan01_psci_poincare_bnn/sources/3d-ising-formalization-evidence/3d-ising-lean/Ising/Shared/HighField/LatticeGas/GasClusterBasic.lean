import Ising.Shared.HighField.LatticeGas.GasClusterDefs

/-!
# Lattice-gas cluster weights: Möbius inversion, bulk weights, translation invariance
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- Restricting to all subsets gives back the lattice-gas polynomial. -/
theorem subGasPoly_self (Λ : Finset Site) (K : ℝ) : subGasPoly Λ K Λ = latticeGasPoly Λ K := by
  rfl

/-- `log Ξ_Λ = Σ_{T ⊆ Λ} gasClusterWeight Λ K T`, coefficientwise. -/
theorem gasLogCoeff_eq_sum_gasClusterWeight (Λ : Finset Site) (K : ℝ) (n : ℕ) :
    gasLogCoeff Λ K n = ∑ T ∈ Λ.powerset, PowerSeries.coeff n (gasClusterWeight Λ K T) := by
  rw [← map_sum]
  unfold gasClusterWeight
  rw [sum_powerset_moebius (subGasLog Λ K) Λ, subGasLog, subGasPoly_self]
  rfl

/-- A site of `T` lies in `nbhd T`. -/
theorem mem_nbhd_of_mem {T : Finset Site} {x : Site} (hx : x ∈ T) : x ∈ nbhd T :=
  Finset.mem_union_left _ hx

/-- The forward neighbours of a site of `T` lie in `nbhd T`. -/
theorem add_unitVec_mem_nbhd {T : Finset Site} {x : Site} (hx : x ∈ T) (d : Fin 3) :
    x + unitVec d ∈ nbhd T := by
  unfold nbhd
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact Or.inr ⟨x, hx, d, Or.inl rfl⟩

/-- The backward neighbours of a site of `T` lie in `nbhd T`. -/
theorem sub_unitVec_mem_nbhd {T : Finset Site} {x : Site} (hx : x ∈ T) (d : Fin 3) :
    x - unitVec d ∈ nbhd T := by
  unfold nbhd
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact Or.inr ⟨x, hx, d, Or.inr rfl⟩

/-- Both ends of a bond cut by `S` lie in `nbhd S`. -/
theorem cut_ends_mem_nbhd {S : Finset Site} {b : Site × Fin 3}
    (hb : ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)) :
    b.1 ∈ nbhd S ∧ b.1 + unitVec b.2 ∈ nbhd S := by
  by_cases h1 : b.1 ∈ S
  · exact ⟨mem_nbhd_of_mem h1, add_unitVec_mem_nbhd h1 _⟩
  · have h2 : b.1 + unitVec b.2 ∈ S := by tauto
    refine ⟨?_, mem_nbhd_of_mem h2⟩
    simpa using sub_unitVec_mem_nbhd h2 b.2

/-- The cut of `S` only involves `S` and its neighbours. -/
theorem cutCount_eq_of_nbhd_subset {Λ Λ' S : Finset Site} (h : nbhd S ⊆ Λ) (h' : nbhd S ⊆ Λ') :
    cutCount Λ S = cutCount Λ' S := by
  unfold cutCount
  congr 1
  ext b
  simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨-, hb⟩
    exact ⟨⟨h' (cut_ends_mem_nbhd hb).1, h' (cut_ends_mem_nbhd hb).2⟩, hb⟩
  · rintro ⟨-, hb⟩
    exact ⟨⟨h (cut_ends_mem_nbhd hb).1, h (cut_ends_mem_nbhd hb).2⟩, hb⟩

/-- `nbhd` is monotone. -/
theorem nbhd_mono {S T : Finset Site} (h : S ⊆ T) : nbhd S ⊆ nbhd T :=
  Finset.union_subset_union h (Finset.biUnion_subset_biUnion_of_subset_left _ h)

/-- A cluster whose neighbourhood lies in `Λ` has the bulk weight. -/
theorem gasClusterWeight_eq_bulkWeight {Λ T : Finset Site} (K : ℝ) (h : nbhd T ⊆ Λ) :
    gasClusterWeight Λ K T = bulkWeight K T := by
  unfold bulkWeight gasClusterWeight subGasLog subGasPoly
  refine Finset.sum_congr rfl fun T' hT' ↦ ?_
  have hS : ∀ S ∈ T'.powerset, cutCount Λ S = cutCount (nbhd T) S := fun S hS ↦ by
    have hST := nbhd_mono ((Finset.mem_powerset.1 hS).trans (Finset.mem_powerset.1 hT'))
    exact cutCount_eq_of_nbhd_subset (hST.trans h) hST
  rw [Finset.sum_congr rfl fun S hS' ↦ by rw [hS S hS']]

/-- Membership in a translate. -/
theorem mem_image_add_iff {S : Finset Site} {a x : Site} :
    x ∈ S.image (· + a) ↔ x - a ∈ S := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    simpa using hy
  · intro hx
    exact Finset.mem_image.2 ⟨x - a, hx, sub_add_cancel x a⟩

/-- Reindexing a sum over the subsets of a translate. -/
theorem sum_powerset_image_add {M : Type*} [AddCommMonoid M] (T : Finset Site) (a : Site)
    (f : Finset Site → M) :
    ∑ S ∈ (T.image (· + a)).powerset, f S = ∑ S ∈ T.powerset, f (S.image (· + a)) := by
  symm
  refine Finset.sum_nbij' (fun S ↦ S.image (· + a)) (fun S ↦ S.image (· - a)) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_powerset.2 (Finset.image_subset_image (Finset.mem_powerset.1 hS))
  · intro S hS
    refine Finset.mem_powerset.2 fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact mem_image_add_iff.1 (Finset.mem_powerset.1 hS hy)
  · intro S _
    rw [Finset.image_image]
    simp [Function.comp_def]
  · intro S _
    rw [Finset.image_image]
    simp [Function.comp_def]
  · intro S _
    rfl

/-- Translating both the region and the set does not change the cut. -/
theorem cutCount_image_add (Λ S : Finset Site) (a : Site) :
    cutCount (Λ.image (· + a)) (S.image (· + a)) = cutCount Λ S := by
  unfold cutCount
  symm
  refine Finset.card_nbij' (fun b ↦ (b.1 + a, b.2)) (fun b ↦ (b.1 - a, b.2)) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_coe, bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, mem_image_add_iff] at hb ⊢
    simp only [add_right_comm _ a, add_sub_cancel_right]
    exact hb
  · intro b hb
    simp only [Finset.mem_coe, bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, mem_image_add_iff] at hb ⊢
    simp only [sub_add_eq_add_sub]
    exact hb
  · intro b _
    simp
  · intro b _
    simp

/-- Translating both the region and the set does not change `subGasPoly`. -/
theorem subGasPoly_image_add (Λ : Finset Site) (K : ℝ) (T : Finset Site) (a : Site) :
    subGasPoly (Λ.image (· + a)) K (T.image (· + a)) = subGasPoly Λ K T := by
  unfold subGasPoly
  rw [sum_powerset_image_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [cutCount_image_add, Finset.card_image_of_injective _ (add_left_injective a)]

/-- Translating both the region and the cluster does not change the cluster weight. -/
theorem gasClusterWeight_image_add (Λ : Finset Site) (K : ℝ) (T : Finset Site) (a : Site) :
    gasClusterWeight (Λ.image (· + a)) K (T.image (· + a)) = gasClusterWeight Λ K T := by
  unfold gasClusterWeight subGasLog
  rw [sum_powerset_image_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [subGasPoly_image_add, ← Finset.image_sdiff _ _ (add_left_injective a),
    Finset.card_image_of_injective _ (add_left_injective a)]

/-- The neighbourhood of a translate is the translate of the neighbourhood. -/
theorem nbhd_image_add (T : Finset Site) (a : Site) :
    nbhd (T.image (· + a)) = (nbhd T).image (· + a) := by
  ext y
  simp only [nbhd, mem_image_add_iff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨x, hx, d, hd⟩
    refine ⟨x - a, hx, d, ?_⟩
    rcases hd with rfl | rfl
    · left
      abel
    · right
      abel
  · rintro ⟨x, hx, d, hd⟩
    refine ⟨x + a, by simpa using hx, d, ?_⟩
    rcases hd with hd | hd
    · left
      rw [sub_eq_iff_eq_add] at hd
      rw [hd]
      abel
    · right
      rw [sub_eq_iff_eq_add] at hd
      rw [hd]
      abel

/-- Translation invariance of the bulk weight. -/
theorem bulkWeight_image_add (K : ℝ) (T : Finset Site) (a : Site) :
    bulkWeight K (T.image (· + a)) = bulkWeight K T := by
  unfold bulkWeight
  rw [nbhd_image_add, gasClusterWeight_image_add]

end Ising3D
