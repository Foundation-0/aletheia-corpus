import Ising.Shared.Anisotropic.Domain.StabCut
import Ising.Shared.Strips.Slices.TransSeries

/-!
# The sharp box formula and strip differences at width `j + 1`

With the sharp extent `combT_clusterWeight_dirExtent` (a cluster contributing at `q^a u^j v^k`
spans at most `a + 1`, `j + 1`, `k + 1` levels in the three directions), the box formula of
`coeff_logSeries_box_dir` holds with extent vectors `e ≤ m` instead of `e ≤ 2 m`
(`combT_coeff_logSeries_box_dir`). Consequently the coefficient of `q^a u^j v^k` in the free
energy `f` is the four-strip mixed difference over the cross-sections
`(N + 1 - ε₀) × (N' + 1 - ε₁)` for every `N ≥ j`, `N' ≥ k`
(`combT_coeff_htFreeEnergy_eq_strip`, `combT_coeff_htFreeEnergy_eq_log_stripRatio`); the library
versions require `N ≥ 2j`, `N' ≥ 2k`.
-/

namespace Ising3D

/-- **Sharp box formula.** The coefficient of `m` in `log Z` of the box `[L 0] × [L 1] × [L 2]`
is `Σ_e w(e) Π_d (L_d - e_d)⁺` over extent vectors `e` with `e_d ≤ m_d` for every direction `d`
(a translation class of clusters of extent `e` spans `e_d + 1` levels in the direction `d`). -/
theorem combT_coeff_logSeries_box_dir (m : Fin 3 →₀ ℕ) :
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
        have h2 := combT_clusterWeight_dirExtent H m hφ d _ _ hx hz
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

/-- **Sharp strip difference.** The coefficient of `q^a u^j v^k` in `f` is the increment in the
length `L ≥ a` of the transverse mixed difference of `log Z` over the strips with cross-sections
`(N + 1 - ε₀) × (N' + 1 - ε₁)`, for any `N ≥ j` and `N' ≥ k`. -/
theorem combT_coeff_htFreeEnergy_eq_strip (a j k L N N' : ℕ) (hL : a ≤ L) (hN : j ≤ N)
    (hN' : k ≤ N') :
    MvPowerSeries.coeff (expo a j k) htFreeEnergy =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℚ) ^ (ε₀ + ε₁) *
        (MvPowerSeries.coeff (2 • expo a j k)
            (htLog (box ![L + 1, N + 1 - ε₀, N' + 1 - ε₁])) -
          MvPowerSeries.coeff (2 • expo a j k)
            (htLog (box ![L, N + 1 - ε₀, N' + 1 - ε₁]))) := by
  obtain ⟨s, w, hs, hsw⟩ := combT_coeff_logSeries_box_dir (expo a j k)
  rw [coeff_htFreeEnergy_eq_sum _ s w hsw]
  simp only [coeff_two_smul_htLog, hsw, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have e0 : e 0 ≤ a := hs e he 0
  have e1 : e 1 ≤ j := hs e he 1
  have e2 : e 2 ≤ k := hs e he 2
  have h0 : L + 1 - e 0 = (L - e 0) + 1 := by omega
  have h1 : N + 1 - e 1 = (N - e 1) + 1 := by omega
  have h2 : N' + 1 - e 2 = (N' - e 2) + 1 := by omega
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.sub_zero, Nat.add_sub_cancel,
    h0, h1, h2, Nat.cast_add, Nat.cast_one]
  ring

/-- The coefficient of `q^a u^j v^k` in `f` as the mixed difference of the coefficients of the
logarithms of the limiting strip ratios over the cross-sections `(N + 1 - ε₀) × (N' + 1 - ε₁)`,
for any `N ≥ j` and `N' ≥ k`. -/
theorem combT_coeff_htFreeEnergy_eq_log_stripRatio (a j k N N' : ℕ) (hN : j ≤ N)
    (hN' : k ≤ N') :
    MvPowerSeries.coeff (expo a j k) htFreeEnergy =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℚ) ^ (ε₀ + ε₁) *
        MvPowerSeries.coeff (expo (2 * a) (2 * j) (2 * k))
          ((PowerSeries.log ℚ).subst (stripRatio (N + 1 - ε₀) (N' + 1 - ε₁) - 1)) := by
  have he : expo (2 * a) (2 * j) (2 * k) = 2 • expo a j k := by
    ext i
    fin_cases i <;> rfl
  rw [combT_coeff_htFreeEnergy_eq_strip a j k (2 * a) N N' (by omega) hN hN']
  refine Finset.sum_congr rfl fun ε₀ _ ↦ Finset.sum_congr rfl fun ε₁ _ ↦ ?_
  rw [coeff_log_stripRatio, he]
  rfl

end Ising3D
