import Ising.Shared.LowTemperature.Expansion.GasDegree
import Ising.Shared.Lattice.Clusters.BoxFormula
import Ising.Shared.Foundations.BondsDensity

/-!
# The low-temperature spin gas: placements and the coefficient limit (`LT-COEFFICIENT-LIMIT`)

Fix an exponent `e = (a, m)` and put `n = d(m)`. The coefficient `c(T) = [q^a u^m] w(T)` is
translation invariant, vanishes at `∅`, and vanishes unless `T` spans fewer than `n` levels in
each direction. Grouping `[q^a u^m] log Ξ_L = Σ_{T ⊆ Λ_L} c(T)` by translation class, each class
represented by its normalised member `T₀ ∈ normClusters n` (inside `[0, n)³`, touching the three
coordinate planes),
`[q^a u^m] log Ξ_L = Σ_{T₀} N_L(T₀) c(T₀)` with `N_L(T₀)` the number of translates of `T₀`
inside `Λ_L`. Since `(L - n)³ ≤ N_L(T₀) ≤ L³`, `N_L(T₀) / L³ → 1`, and
`L^{-3} [q^a u^m] log Ξ_L → Σ_{T₀} c(T₀) =: lowTM_lim e`, in `ℝ` and hence in `ℚ`; this limit is
the coefficient of `lowT_freeEnergy`.
-/

open Filter Topology

namespace Ising3D

/-- The number `N_L(T₀)` of translates of `T₀` contained in the cube `Λ_L`. -/
noncomputable def lowTM_place (T₀ : Finset Site) (L : ℕ) : ℕ :=
  ((lowT_cube L).filter fun a ↦ T₀.image (· + a) ⊆ lowT_cube L).card

/-- The limit coefficient `Σ_{T₀ ∈ normClusters (d(m))} [x^e] w(T₀)`, `m = e_1`. -/
noncomputable def lowTM_lim (e : Fin 2 →₀ ℕ) : ℚ :=
  ∑ T₀ ∈ normClusters (lowT_d (e 1)), MvPowerSeries.coeff e (lowTM_w T₀)

/-- Grouping by translation class: a translation-invariant function of finite site sets that
vanishes at `∅` and on sets spanning `n` or more levels in some direction sums, over the subsets
of a box, to the sum over the normalised clusters of its value times the number of translates in
the box. -/
theorem lowTM_sum_powerset_box (c : Finset Site → ℚ) (n : ℕ) (L : Fin 3 → ℕ)
    (hinv : ∀ T a, c (T.image (· + a)) = c T) (hne : c ∅ = 0)
    (hext : ∀ T, c T ≠ 0 → ∀ d, ∀ x ∈ T, ∀ y ∈ T, |x d - y d| < (n : ℤ)) :
    ∑ T ∈ (box L).powerset, c T = ∑ T₀ ∈ normClusters n,
      (((box L).filter fun a ↦ T₀.image (· + a) ⊆ box L).card : ℚ) * c T₀ := by
  have hsig : ∑ T₀ ∈ normClusters n,
      (((box L).filter fun a ↦ T₀.image (· + a) ⊆ box L).card : ℚ) * c T₀ =
      ∑ p ∈ (normClusters n).sigma fun T₀ ↦ (box L).filter fun a ↦ T₀.image (· + a) ⊆ box L,
        c (p.1.image (· + p.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun T₀ _ ↦ ?_
    rw [Finset.sum_congr rfl fun a _ ↦ hinv T₀ a, Finset.sum_const, nsmul_eq_mul]
  rw [hsig]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p.1.image (· + p.2)) ?_ ?_ ?_ fun _ _ _ ↦ rfl
  · rintro ⟨T₀, a⟩ hp -
    exact Finset.mem_powerset.2 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2
  · rintro ⟨T₁, a₁⟩ h₁ - ⟨T₂, a₂⟩ h₂ - h
    simp only [Finset.mem_sigma] at h₁ h₂ h
    have hmin : ∀ T T' : Finset Site, T ∈ normClusters n → T' ∈ normClusters n →
        ∀ b b' : Site, T.image (· + b) = T'.image (· + b') → ∀ d, b' d ≤ b d := by
      intro T T' hT hT' b b' hb d
      obtain ⟨x, hx, hx0⟩ := (Finset.mem_filter.1 hT).2 d
      have hx' : x + b - b' ∈ T' := by
        rw [← mem_image_add_iff, ← hb, mem_image_add_iff, add_sub_cancel_right]
        exact hx
      have := (mem_box.1 ((Finset.mem_powerset.1 (Finset.mem_filter.1 hT').1) hx') d).1
      simp only [Pi.sub_apply, Pi.add_apply] at this
      omega
    have ha : a₁ = a₂ := funext fun d ↦
      le_antisymm (hmin _ _ h₂.1 h₁.1 _ _ h.symm d) (hmin _ _ h₁.1 h₂.1 _ _ h d)
    subst ha
    have hT : T₁ = T₂ := Finset.image_injective (add_left_injective a₁) h
    subst hT
    rfl
  · intro T hT hw
    have hTL := Finset.mem_powerset.1 hT
    have hne' : T.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      exact hw hne
    obtain ⟨a, ha_le, ha_mem⟩ : ∃ a : Site, (∀ y ∈ T, ∀ d, a d ≤ y d) ∧
        ∀ d, ∃ z ∈ T, z d = a d := by
      refine ⟨fun d ↦ T.inf' hne' fun x ↦ x d, fun y hy d ↦
        Finset.inf'_le (fun x : Site ↦ x d) hy, fun d ↦ ?_⟩
      obtain ⟨z, hz, h⟩ := Finset.exists_mem_eq_inf' hne' fun x : Site ↦ x d
      exact ⟨z, hz, h.symm⟩
    have hback : (T.image (· - a)).image (· + a) = T := by
      rw [Finset.image_image]
      simp [Function.comp_def]
    have hT₀ : T.image (· - a) ∈ normClusters n := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun y hy ↦ ?_, fun d ↦ ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        rw [mem_box]
        intro d
        obtain ⟨z, hz, hza⟩ := ha_mem d
        have h1 := ha_le x hx d
        have h2 := hext T hw d x hx z hz
        rw [abs_lt] at h2
        simp only [Pi.sub_apply]
        omega
      · obtain ⟨z, hz, hza⟩ := ha_mem d
        exact ⟨z - a, Finset.mem_image_of_mem _ hz, by simp [hza]⟩
    refine ⟨⟨T.image (· - a), a⟩, Finset.mem_sigma.2 ⟨hT₀, Finset.mem_filter.2 ⟨?_, ?_⟩⟩,
      ?_, ?_⟩
    · show a ∈ box L
      rw [mem_box]
      intro d
      obtain ⟨z, hz, hza⟩ := ha_mem d
      rw [← hza]
      exact mem_box.1 (hTL hz) d
    · rw [hback]
      exact hTL
    · dsimp only
      rw [hback]
      exact hw
    · exact hback

/-- `[x^e] log Ξ_L = Σ_{T₀ ∈ normClusters (d(m))} N_L(T₀) [x^e] w(T₀)`, `m = e_1`. -/
theorem lowTM_coeff_logXi_eq (e : Fin 2 →₀ ℕ) (L : ℕ) :
    MvPowerSeries.coeff e (lowT_logXi L) = ∑ T₀ ∈ normClusters (lowT_d (e 1)),
      (lowTM_place T₀ L : ℚ) * MvPowerSeries.coeff e (lowTM_w T₀) := by
  rw [lowTM_logXi_eq_sum, map_sum]
  exact lowTM_sum_powerset_box (fun T ↦ MvPowerSeries.coeff e (lowTM_w T)) _ _
    (fun T a ↦ by simp only [lowTM_w_image_add]) (by simp only [lowTM_w_empty, map_zero])
    fun T hT d x hx y hy ↦ lowTM_w_extent T e hT d x y hx hy

/-- `(L - n)³ ≤ N_L(T₀) ≤ L³` for a normalised cluster `T₀ ⊆ [0, n)³`. -/
theorem lowTM_place_bounds (n L : ℕ) {T₀ : Finset Site} (hT₀ : T₀ ∈ normClusters n) :
    (L - n) ^ 3 ≤ lowTM_place T₀ L ∧ lowTM_place T₀ L ≤ L ^ 3 := by
  have hcube : (lowT_cube L).card = L ^ 3 := by
    rw [lowT_cube, card_box]
    ring
  refine ⟨?_, (Finset.card_filter_le _ _).trans hcube.le⟩
  have hsub : (box fun _ ↦ L - n) ⊆
      (lowT_cube L).filter fun a ↦ T₀.image (· + a) ⊆ lowT_cube L := by
    intro a ha
    have ha' := mem_box.1 ha
    refine Finset.mem_filter.2 ⟨?_, fun y hy ↦ ?_⟩
    · rw [lowT_cube, mem_box]
      intro d
      have := ha' d
      omega
    · have hy' := mem_box.1 ((Finset.mem_powerset.1 (Finset.mem_filter.1 hT₀).1)
        (mem_image_add_iff.1 hy))
      rw [lowT_cube, mem_box]
      intro d
      have h1 := ha' d
      have h2 := hy' d
      simp only [Pi.sub_apply] at h2
      omega
  have h := Finset.card_le_card hsub
  rw [card_box] at h
  rw [lowTM_place]
  calc (L - n) ^ 3 = (L - n) * (L - n) * (L - n) := by ring
    _ ≤ _ := h

/-- `N_L(T₀) / L³ → 1` for every normalised cluster. -/
theorem lowTM_tendsto_place (n : ℕ) {T₀ : Finset Site} (hT₀ : T₀ ∈ normClusters n) :
    Tendsto (fun L : ℕ ↦ (lowTM_place T₀ L : ℝ) / (L : ℝ) ^ 3) atTop (𝓝 1) := by
  have h1 : Tendsto (fun L : ℕ ↦ (1 - (n : ℝ) / L) ^ 3) atTop (𝓝 1) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_sub 1).pow 3
    simpa using this
  have hlow : Tendsto (fun L : ℕ ↦ ((L - n : ℕ) : ℝ) ^ 3 / (L : ℝ) ^ 3) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with L hL
    have hL0 : (L : ℝ) ≠ 0 := by
      have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      exact this.ne'
    rw [one_sub_div hL0, div_pow, Nat.cast_sub (by omega)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards with L
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (lowTM_place_bounds n L hT₀).1
  · filter_upwards with L
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (lowTM_place_bounds n L hT₀).2

/-- `L^{-3} [x^e] log Ξ_L → lowTM_lim e` in `ℝ`. -/
theorem lowTM_tendsto_real (e : Fin 2 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ ((MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ)) atTop
      (𝓝 ((lowTM_lim e : ℚ) : ℝ)) := by
  have h : Tendsto (fun L : ℕ ↦ ∑ T₀ ∈ normClusters (lowT_d (e 1)),
      (lowTM_place T₀ L : ℝ) / (L : ℝ) ^ 3 * ((MvPowerSeries.coeff e (lowTM_w T₀) : ℚ) : ℝ))
      atTop (𝓝 (∑ T₀ ∈ normClusters (lowT_d (e 1)),
        1 * ((MvPowerSeries.coeff e (lowTM_w T₀) : ℚ) : ℝ))) :=
    tendsto_finsetSum _ fun T₀ hT₀ ↦ (lowTM_tendsto_place _ hT₀).mul_const _
  simp only [one_mul] at h
  rw [lowTM_lim]
  push_cast
  refine h.congr fun L ↦ ?_
  rw [lowTM_coeff_logXi_eq]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun T₀ _ ↦ by ring

/-- `L^{-3} [x^e] log Ξ_L → lowTM_lim e` in `ℚ`. -/
theorem lowTM_tendsto_rat (e : Fin 2 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3) atTop
      (𝓝 (lowTM_lim e)) :=
  Rat.isEmbedding_coe_real.tendsto_nhds_iff.2 (lowTM_tendsto_real e)

/-- The coefficients of the formal reduced pressure are the limits `lowTM_lim e`. -/
theorem lowTM_coeff_freeEnergy (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e lowT_freeEnergy = lowTM_lim e :=
  (lowTM_tendsto_rat e).limUnder_eq

end Ising3D
