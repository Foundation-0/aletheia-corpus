import Ising.Shared.Lattice.Clusters.CutLevels
import Ising.Shared.Strips.Slices.StripDifference

/-!
# The box formula with sharp extents

The coefficient of `m` in `f` is the mixed difference of `log Z` over the eight boxes with sides
`m d + 1 - ε d`.
-/

open Filter Topology

namespace Ising3D

/-- The box formula with sharp extents `e d ≤ m d`. -/
theorem coeff_logSeries_box_tight (m : Fin 3 →₀ ℕ) :
    ∃ (s : Finset (Fin 3 → ℕ)) (w : (Fin 3 → ℕ) → ℚ),
      (∀ e ∈ s, ∀ d, e d ≤ m d) ∧
      ∀ L : Fin 3 → ℕ, MvPowerSeries.coeff m (logSeries (bonds (box L))) =
        ∑ e ∈ s, w e * ∏ d, ((L d - e d : ℕ) : ℚ) := by
  classical
  -- normalised clusters: bond sets in the box `Π_d [0, m_d]` meeting every plane `x d = 0`
  let 𝒢 : Finset (Finset Bond) := (bonds (box fun d ↦ m d + 1)).powerset.filter
    fun G ↦ ∀ d, ∃ x ∈ sitesOf G, x d = 0
  -- the extent vector of a cluster
  let ext : Finset Bond → Fin 3 → ℕ := fun G d ↦ (sitesOf G).sup fun x ↦ (x d).toNat
  -- the admissible translation vectors of a normalised cluster
  let A : Finset Bond → (Fin 3 → ℕ) → Finset Site := fun G L ↦
    Fintype.piFinset fun d ↦ Finset.Ico (0 : ℤ) ((L d - ext G d : ℕ) : ℤ)
  have hcube : ∀ G ∈ 𝒢, ∀ x ∈ sitesOf G, ∀ d, 0 ≤ x d ∧ x d ≤ (m d : ℤ) := by
    intro G hG x hx d
    have := mem_box.1 (subset_bonds_iff.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hG).1)
      x hx) d
    omega
  have hzero : ∀ G ∈ 𝒢, ∀ d, ∃ x ∈ sitesOf G, x d = 0 := fun G hG ↦ (Finset.mem_filter.1 hG).2
  have hext : ∀ G ∈ 𝒢, ∀ d, ∃ x ∈ sitesOf G, (x d).toNat = ext G d := by
    intro G hG d
    obtain ⟨x, hx, -⟩ := hzero G hG d
    obtain ⟨y, hy, h⟩ := Finset.exists_mem_eq_sup _ ⟨x, hx⟩ fun x : Site ↦ (x d).toNat
    exact ⟨y, hy, h.symm⟩
  have hle : ∀ G, ∀ x ∈ sitesOf G, ∀ d, (x d).toNat ≤ ext G d := fun G x hx d ↦
    Finset.le_sup (f := fun x : Site ↦ (x d).toNat) hx
  have hA : ∀ G L a, a ∈ A G L ↔ ∀ d, 0 ≤ a d ∧ a d < ((L d - ext G d : ℕ) : ℤ) := by
    intro G L a
    simp [A, Fintype.mem_piFinset, Finset.mem_Ico]
  refine ⟨𝒢.image ext, fun e ↦ ∑ G ∈ 𝒢.filter (ext · = e), MvPowerSeries.coeff m (clusterWeight G),
    ?_, fun L ↦ ?_⟩
  · simp only [Finset.mem_image]
    rintro e ⟨G, hG, rfl⟩ d
    refine Finset.sup_le fun x hx ↦ ?_
    have := hcube G hG x hx d
    omega
  rw [logSeries_eq_sum_clusterWeight, map_sum]
  have hrhs : ∑ e ∈ 𝒢.image ext, (∑ G ∈ 𝒢.filter (ext · = e),
      MvPowerSeries.coeff m (clusterWeight G)) * ∏ d, ((L d - e d : ℕ) : ℚ) =
      ∑ G ∈ 𝒢, MvPowerSeries.coeff m (clusterWeight G) * ∏ d, ((L d - ext G d : ℕ) : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun G hG ↦ Finset.mem_image_of_mem ext hG)
      (fun G ↦ MvPowerSeries.coeff m (clusterWeight G) * ∏ d, ((L d - ext G d : ℕ) : ℚ))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    rw [(Finset.mem_filter.1 hG).2]
  have hcount : ∀ G, ∑ a ∈ A G L, MvPowerSeries.coeff m (clusterWeight (shift a G)) =
      MvPowerSeries.coeff m (clusterWeight G) * ∏ d, ((L d - ext G d : ℕ) : ℚ) := by
    intro G
    simp [A, clusterWeight_shift, Int.card_Ico, mul_comm]
  rw [hrhs, ← Finset.sum_congr rfl fun G _ ↦ hcount G,
    Finset.sum_sigma' 𝒢 (fun G ↦ A G L) fun G a ↦ MvPowerSeries.coeff m (clusterWeight (shift a G))]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ shift x.2 x.1) ?_ ?_ ?_ fun _ _ _ ↦ rfl
  · rintro ⟨G, a⟩ hGa -
    obtain ⟨hG, ha⟩ := Finset.mem_sigma.1 hGa
    rw [Finset.mem_powerset, subset_bonds_iff]
    intro y hy
    rw [mem_sitesOf_shift] at hy
    rw [mem_box]
    intro d
    have h1 := hcube G hG _ hy d
    have h2 := hle G _ hy d
    have h3 := (hA G L a).1 ha d
    simp only [Pi.sub_apply] at h1 h2
    omega
  · rintro ⟨G₁, a₁⟩ h₁ - ⟨G₂, a₂⟩ h₂ - h
    simp only [Finset.mem_sigma] at h₁ h₂ h
    have hmin : ∀ G G' : Finset Bond, G ∈ 𝒢 → G' ∈ 𝒢 → ∀ b b' : Site,
        shift b G = shift b' G' → ∀ d, b' d ≤ b d := by
      intro G G' hG hG' b b' hb d
      obtain ⟨x, hx, hx0⟩ := hzero G hG d
      have hx' : x + b - b' ∈ sitesOf G' := by
        rw [← mem_sitesOf_shift, ← hb, mem_sitesOf_shift, add_sub_cancel_right]
        exact hx
      have := (hcube G' hG' _ hx' d).1
      simp only [Pi.sub_apply, Pi.add_apply] at this
      omega
    have ha : a₁ = a₂ := funext fun d ↦
      le_antisymm (hmin _ _ h₂.1 h₁.1 _ _ h.symm d) (hmin _ _ h₁.1 h₂.1 _ _ h d)
    subst ha
    have hG : G₁ = G₂ := calc
      G₁ = shift (-a₁) (shift a₁ G₁) := by rw [shift_shift, add_neg_cancel, shift_zero]
      _ = shift (-a₁) (shift a₁ G₂) := by rw [h]
      _ = G₂ := by rw [shift_shift, add_neg_cancel, shift_zero]
    subst hG
    rfl
  · intro H hH hφ
    rw [Finset.mem_powerset, subset_bonds_iff] at hH
    have hne : H.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      exact hφ (by rw [clusterWeight_empty, map_zero])
    obtain ⟨b₀, hb₀⟩ := hne
    have hS : (sitesOf H).Nonempty :=
      ⟨b₀.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb₀)⟩
    let a : Site := fun d ↦ ((sitesOf H).image fun x ↦ x d).min' (hS.image _)
    have ha_le : ∀ y ∈ sitesOf H, ∀ d, a d ≤ y d := fun y hy d ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)
    have ha_mem : ∀ d, ∃ z ∈ sitesOf H, z d = a d := fun d ↦
      Finset.mem_image.1 (Finset.min'_mem _ _)
    have hsites : ∀ x, x ∈ sitesOf (shift (-a) H) ↔ x + a ∈ sitesOf H := fun x ↦ by
      rw [mem_sitesOf_shift, sub_neg_eq_add]
    have hback : shift a (shift (-a) H) = H := by rw [shift_shift, neg_add_cancel, shift_zero]
    have hG₀ : shift (-a) H ∈ 𝒢 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (subset_bonds_iff.2 fun x hx ↦ ?_),
        fun d ↦ ?_⟩
      · rw [hsites] at hx
        rw [mem_box]
        intro d
        obtain ⟨z, hz, hza⟩ := ha_mem d
        have h1 := ha_le _ hx d
        have h2 := clusterWeight_dirExtent_tight H m hφ d _ _ hx hz
        simp only [Pi.add_apply] at h1 h2
        rw [abs_le] at h2
        push_cast
        omega
      · obtain ⟨z, hz, hza⟩ := ha_mem d
        refine ⟨z - a, (hsites _).2 (by rwa [sub_add_cancel]), ?_⟩
        simp [hza]
    refine ⟨⟨shift (-a) H, a⟩, Finset.mem_sigma.2 ⟨hG₀, (hA _ L a).2 fun d ↦ ?_⟩, ?_, ?_⟩
    · obtain ⟨z, hz, hza⟩ := ha_mem d
      obtain ⟨x, hx, hxe⟩ := hext _ hG₀ d
      have h1 := (hcube _ hG₀ x hx d).1
      have h2 := mem_box.1 (hH _ ((hsites x).1 hx)) d
      have h3 := (mem_box.1 (hH z hz) d).1
      simp only [Pi.add_apply] at h2
      dsimp only
      omega
    · dsimp only
      rw [hback]
      exact hφ
    · exact hback

/-- The coefficient of `m` in the reduced free energy is the three-axis mixed difference of the
coefficients of `log Z` over the eight boxes with sides `L d - ε d`, as soon as `L d ≥ m d + 1`. -/
theorem coeff_htFreeEnergy_eq_mixedDifference_tight (m : Fin 3 →₀ ℕ) (L : Fin 3 → ℕ)
    (hL : ∀ d, m d + 1 ≤ L d) :
    MvPowerSeries.coeff m htFreeEnergy =
      ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
        MvPowerSeries.coeff m (logSeries (bonds (box fun d ↦ L d - (ε d : ℕ)))) := by
  obtain ⟨s, w, hs, hsw⟩ := coeff_logSeries_box_tight m
  rw [coeff_htFreeEnergy_eq_sum m s w hsw]
  simp only [hsw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have key : ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
      ∏ d, ((L d - (ε d : ℕ) - e d : ℕ) : ℚ) = 1 := by
    simp_rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun d (j : Fin 2) ↦ (-1 : ℚ) ^ (j : ℕ) * ((L d - j - e d : ℕ) : ℚ)]
    refine Finset.prod_eq_one fun d _ ↦ ?_
    have h1 := hs e he d
    have h2 := hL d
    have h3 : L d - 0 - e d = (L d - 1 - e d) + 1 := by omega
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul, h3,
      Nat.cast_add, Nat.cast_one]
    ring
  symm
  calc ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
        (w e * ∏ d, ((L d - (ε d : ℕ) - e d : ℕ) : ℚ))
      = w e * ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
          ∏ d, ((L d - (ε d : ℕ) - e d : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ε _ ↦ by ring
    _ = w e := by rw [key, mul_one]

end Ising3D
