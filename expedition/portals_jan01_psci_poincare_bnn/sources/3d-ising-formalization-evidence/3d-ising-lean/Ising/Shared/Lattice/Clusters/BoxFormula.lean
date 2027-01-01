import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Lattice.Clusters.MoebiusInversion
import Ising.Shared.Foundations.ShiftInvariance
import Ising.Shared.Lattice.Clusters.ClusterExtent

/-!
# The coefficients of `log Z` of a box as functions of the side lengths
-/

namespace Ising3D

/-- Membership in the box `[L 0] × [L 1] × [L 2]`, coordinatewise. -/
theorem mem_box {L : Fin 3 → ℕ} {x : Site} : x ∈ box L ↔ ∀ d, 0 ≤ x d ∧ x d < L d := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Ico]

/-- A bond set consists of bonds of `Λ` iff all of its sites lie in `Λ`. -/
theorem subset_bonds_iff {G : Finset Bond} {Λ : Finset Site} :
    G ⊆ bonds Λ ↔ ∀ x ∈ sitesOf G, x ∈ Λ := by
  constructor
  · intro h x hx
    simp only [sitesOf, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (Finset.mem_product.1 (Finset.mem_filter.1 (h hb)).1).1
    · exact (Finset.mem_filter.1 (h hb)).2
  · intro h b hb
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h _ ?_, Finset.mem_univ _⟩, h _ ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)

/-- The sites of the translate `G + a` are the translates of the sites of `G`. -/
theorem mem_sitesOf_shift {a x : Site} {G : Finset Bond} :
    x ∈ sitesOf (shift a G) ↔ x - a ∈ sitesOf G := by
  simp only [sitesOf, shift, Finset.mem_union, Finset.mem_image, Prod.exists, eq_sub_iff_add_eq,
    Prod.mk.injEq]
  constructor
  · rintro (⟨_, _, ⟨y, c, hy, rfl, rfl⟩, rfl⟩ | ⟨_, _, ⟨y, c, hy, rfl, rfl⟩, rfl⟩)
    · exact Or.inl ⟨y, c, hy, rfl⟩
    · exact Or.inr ⟨y, c, hy, add_right_comm _ _ _⟩
  · rintro (⟨y, c, hy, h⟩ | ⟨y, c, hy, h⟩)
    · exact Or.inl ⟨_, _, ⟨y, c, hy, rfl, rfl⟩, h⟩
    · exact Or.inr ⟨_, _, ⟨y, c, hy, rfl, rfl⟩, by rw [← h, add_right_comm]⟩

/-- Translating twice is translating by the sum. -/
theorem shift_shift (a b : Site) (G : Finset Bond) : shift a (shift b G) = shift (b + a) G := by
  simp [shift, Finset.image_image, Function.comp_def, add_assoc]

/-- Translating by `0` does nothing. -/
theorem shift_zero (G : Finset Bond) : shift 0 G = G := by
  simp [shift]

/-- For each monomial `m`, the coefficient of `m` in `log Z` of the box `[L 0] × [L 1] × [L 2]`
is a finite combination `Σ_e w(e) Π_d (L_d - e_d)⁺` over extent vectors `e` with
`e_d ≤ 2 |m|` (truncated subtraction): the number of translates inside the box of a cluster of
extent `e`. -/
theorem coeff_logSeries_box (m : Fin 3 →₀ ℕ) :
    ∃ (s : Finset (Fin 3 → ℕ)) (w : (Fin 3 → ℕ) → ℚ),
      (∀ e ∈ s, ∀ d, e d ≤ 2 * m.degree) ∧
      ∀ L : Fin 3 → ℕ, MvPowerSeries.coeff m (logSeries (bonds (box L))) =
        ∑ e ∈ s, w e * ∏ d, ((L d - e d : ℕ) : ℚ) := by
  classical
  -- normalised clusters: bond sets in the cube `[0, 2|m|]³` meeting every plane `x d = 0`
  let 𝒢 : Finset (Finset Bond) := (bonds (box fun _ ↦ 2 * m.degree + 1)).powerset.filter
    fun G ↦ ∀ d, ∃ x ∈ sitesOf G, x d = 0
  -- the extent vector of a cluster
  let ext : Finset Bond → Fin 3 → ℕ := fun G d ↦ (sitesOf G).sup fun x ↦ (x d).toNat
  -- the admissible translation vectors of a normalised cluster
  let A : Finset Bond → (Fin 3 → ℕ) → Finset Site := fun G L ↦
    Fintype.piFinset fun d ↦ Finset.Ico (0 : ℤ) ((L d - ext G d : ℕ) : ℤ)
  have hcube : ∀ G ∈ 𝒢, ∀ x ∈ sitesOf G, ∀ d, 0 ≤ x d ∧ x d ≤ 2 * (m.degree : ℤ) := by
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
        have h2 := clusterWeight_extent H m hφ d _ _ hx hz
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

end Ising3D
