import Ising.Shared.MagneticField.Planar.Definitions
import Ising.Shared.LowTemperature.Expansion.Coeff

/-!
# The two-dimensional model in a field: cluster expansion and the coefficient limit

A subset `S` of the plane `x = 0` has `A(S) = |S|` (`lowTG_A_eq_card_of_plane`), so
`Ξ_L = lowTM_poly (square)` and `log Ξ_L = Σ_{T ⊆ square} w(T)` with the cluster weights `w` of
`LowTGasBasic`. The square is the box `[1] × [L] × [L]`, so the grouping into translation classes
`lowTM_sum_powerset_box` applies: `[x^e] log Ξ_L = Σ_{T₀} N_L(T₀) [x^e] w(T₀)` over the
normalised clusters `T₀ ∈ normClusters (d(m))`, `N_L(T₀)` the number of translates of `T₀` in
the square. A normalised cluster with a site off the plane `x = 0` has no translate in the square;
one inside the plane has `(L - n)² ≤ N_L(T₀) ≤ L²`. Hence `L^{-2} [x^e] log Ξ_L` converges to the
sum of `[x^e] w(T₀)` over the normalised clusters in the plane `x = 0`. The support and the top
coefficients follow from those of the cluster weights, the extremal clusters being planar.
-/

open Filter Topology

namespace Ising3D

/-! ### The square as a box and the cluster expansion -/

/-- The square `{0} × [0, L)²` is the box `[1] × [L] × [L]`. -/
theorem planeFldM_square_eq_box (L : ℕ) : planeFld_square L = box ![1, L, L] := by
  ext v
  rw [planeFld_square, lowTM_mem_prect, mem_box]
  constructor
  · rintro ⟨h0, h1, h2⟩ d
    fin_cases d <;> simp <;> omega
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp at h0 h1 h2
    omega

/-- Every set in the square has `A(S) = |S|`: it lies in the plane `x = 0`. -/
theorem planeFldM_A_eq_card {L : ℕ} {S : Finset Site} (hS : S ⊆ planeFld_square L) :
    lowT_A S = S.card :=
  lowTG_A_eq_card_of_plane (x₀ := 0) fun _ hv ↦ (lowTM_mem_prect.1 (hS hv)).1

/-- `Ξ_L` is the sub-region polynomial of the square. -/
theorem planeFldM_Xi_eq (L : ℕ) : planeFld_Xi L = lowTM_poly (planeFld_square L) := by
  unfold planeFld_Xi lowTM_poly
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [planeFldM_A_eq_card (Finset.mem_powerset.1 hS)]

/-- `log Ξ_L` is the formal logarithm of the sub-region polynomial of the square. -/
theorem planeFldM_logXi_eq (L : ℕ) : planeFld_logXi L = lowTM_log (planeFld_square L) := by
  rw [planeFld_logXi, planeFldM_Xi_eq]
  rfl

/-- Möbius inversion: `log Ξ_L = Σ_{T ⊆ square} w(T)`. -/
theorem planeFldM_logXi_eq_sum (L : ℕ) :
    planeFld_logXi L = ∑ T ∈ (planeFld_square L).powerset, lowTM_w T := by
  rw [planeFldM_logXi_eq]
  exact (sum_powerset_moebius lowTM_log (planeFld_square L)).symm

/-! ### Placements in the square -/

/-- The number `N_L(T₀)` of translates of `T₀` contained in the square `{0} × [0, L)²`. -/
noncomputable def planeFldM_place (T₀ : Finset Site) (L : ℕ) : ℕ :=
  ((planeFld_square L).filter fun a ↦ T₀.image (· + a) ⊆ planeFld_square L).card

/-- The limit coefficient: the sum of `[x^e] w(T₀)` over the normalised clusters
`T₀ ∈ normClusters (d(m))`, `m = e_1`, that lie in the plane `x = 0`. -/
noncomputable def planeFldM_lim (e : Fin 2 →₀ ℕ) : ℚ :=
  ∑ T₀ ∈ (normClusters (lowT_d (e 1))).filter (fun T ↦ ∀ x ∈ T, x 0 = 0),
    MvPowerSeries.coeff e (lowTM_w T₀)

/-- `[x^e] log Ξ_L = Σ_{T₀ ∈ normClusters (d(m))} N_L(T₀) [x^e] w(T₀)`, `m = e_1`. -/
theorem planeFldM_coeff_logXi_eq (e : Fin 2 →₀ ℕ) (L : ℕ) :
    MvPowerSeries.coeff e (planeFld_logXi L) = ∑ T₀ ∈ normClusters (lowT_d (e 1)),
      (planeFldM_place T₀ L : ℚ) * MvPowerSeries.coeff e (lowTM_w T₀) := by
  rw [planeFldM_logXi_eq_sum, map_sum]
  unfold planeFldM_place
  rw [planeFldM_square_eq_box]
  exact lowTM_sum_powerset_box (fun T ↦ MvPowerSeries.coeff e (lowTM_w T)) _ _
    (fun T a ↦ by simp only [lowTM_w_image_add]) (by simp only [lowTM_w_empty, map_zero])
    fun T hT d x hx y hy ↦ lowTM_w_extent T e hT d x y hx hy

/-- A cluster with a site off the plane `x = 0` has no translate in the square (translations by
vectors of the square keep the `x`-coordinate of a normalised cluster, which is `≥ 0`). -/
theorem planeFldM_place_eq_zero {n L : ℕ} {T₀ : Finset Site} (hT₀ : T₀ ∈ normClusters n)
    (h : ¬ ∀ x ∈ T₀, x 0 = 0) : planeFldM_place T₀ L = 0 := by
  push Not at h
  obtain ⟨x, hx, hx0⟩ := h
  have hx' := (mem_box.1 ((Finset.mem_powerset.1 (Finset.mem_filter.1 hT₀).1) hx) 0).1
  rw [planeFldM_place, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha hsub
  have h1 := (lowTM_mem_prect.1 (hsub (Finset.mem_image_of_mem _ hx))).1
  have h2 := (lowTM_mem_prect.1 ha).1
  simp only [Pi.add_apply] at h1
  omega

/-- `(L - n)² ≤ N_L(T₀) ≤ L²` for a normalised cluster `T₀ ⊆ [0, n)³` in the plane `x = 0`. -/
theorem planeFldM_place_bounds {n L : ℕ} {T₀ : Finset Site} (hT₀ : T₀ ∈ normClusters n)
    (h : ∀ x ∈ T₀, x 0 = 0) :
    (L - n) ^ 2 ≤ planeFldM_place T₀ L ∧ planeFldM_place T₀ L ≤ L ^ 2 := by
  have hcard : ∀ k : ℕ, (planeFld_square k).card = k ^ 2 := fun k ↦ by
    rw [planeFld_square, lowTM_card_prect, sq]
  refine ⟨?_, (Finset.card_filter_le _ _).trans (hcard L).le⟩
  have hsub : planeFld_square (L - n) ⊆
      (planeFld_square L).filter fun a ↦ T₀.image (· + a) ⊆ planeFld_square L := by
    intro a ha
    rw [planeFld_square, lowTM_mem_prect] at ha
    refine Finset.mem_filter.2 ⟨?_, fun y hy ↦ ?_⟩
    · rw [planeFld_square, lowTM_mem_prect]
      omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hx' := mem_box.1 ((Finset.mem_powerset.1 (Finset.mem_filter.1 hT₀).1) hx)
      have hx0 := h x hx
      have h1 := hx' 1
      have h2 := hx' 2
      rw [planeFld_square, lowTM_mem_prect]
      simp only [Pi.add_apply]
      omega
  have h := Finset.card_le_card hsub
  rwa [hcard] at h

/-- `N_L(T₀) / L² → 1` for a normalised cluster in the plane `x = 0`, and `→ 0` otherwise. -/
theorem planeFldM_tendsto_place {n : ℕ} {T₀ : Finset Site} (hT₀ : T₀ ∈ normClusters n) :
    Tendsto (fun L : ℕ ↦ (planeFldM_place T₀ L : ℝ) / (L : ℝ) ^ 2) atTop
      (𝓝 (if ∀ x ∈ T₀, x 0 = 0 then 1 else 0)) := by
  split_ifs with hflat
  · have h1 : Tendsto (fun L : ℕ ↦ (1 - (n : ℝ) / L) ^ 2) atTop (𝓝 1) := by
      have := ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_sub 1).pow 2
      simpa using this
    have hlow : Tendsto (fun L : ℕ ↦ ((L - n : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (n + 1)] with L hL
      have hL0 : (L : ℝ) ≠ 0 := by
        have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
        exact this.ne'
      rw [one_sub_div hL0, div_pow, Nat.cast_sub (by omega)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards with L
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (planeFldM_place_bounds hT₀ hflat).1
    · filter_upwards with L
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (planeFldM_place_bounds hT₀ hflat).2
  · simp only [planeFldM_place_eq_zero hT₀ hflat, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds

/-! ### The limit -/

/-- `L^{-2} [x^e] log Ξ_L → planeFldM_lim e` in `ℝ`. -/
theorem planeFldM_tendsto_real (e : Fin 2 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ ((MvPowerSeries.coeff e (planeFld_logXi L) / (L : ℚ) ^ 2 : ℚ) : ℝ))
      atTop (𝓝 ((planeFldM_lim e : ℚ) : ℝ)) := by
  have h : Tendsto (fun L : ℕ ↦ ∑ T₀ ∈ normClusters (lowT_d (e 1)),
      (planeFldM_place T₀ L : ℝ) / (L : ℝ) ^ 2 *
        ((MvPowerSeries.coeff e (lowTM_w T₀) : ℚ) : ℝ))
      atTop (𝓝 (∑ T₀ ∈ normClusters (lowT_d (e 1)),
        (if ∀ x ∈ T₀, x 0 = 0 then 1 else 0) *
          ((MvPowerSeries.coeff e (lowTM_w T₀) : ℚ) : ℝ))) :=
    tendsto_finsetSum _ fun T₀ hT₀ ↦ (planeFldM_tendsto_place hT₀).mul_const _
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at h
  rw [planeFldM_lim]
  push_cast
  refine h.congr fun L ↦ ?_
  rw [planeFldM_coeff_logXi_eq]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun T₀ _ ↦ by ring

/-- `L^{-2} [x^e] log Ξ_L → planeFldM_lim e` in `ℚ`. -/
theorem planeFldM_tendsto_rat (e : Fin 2 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ MvPowerSeries.coeff e (planeFld_logXi L) / (L : ℚ) ^ 2) atTop
      (𝓝 (planeFldM_lim e)) :=
  Rat.isEmbedding_coe_real.tendsto_nhds_iff.2 (planeFldM_tendsto_real e)

/-- The coefficients of the formal reduced pressure `f` are the limits `planeFldM_lim e`. -/
theorem planeFldM_coeff_freeEnergy (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e planeFld_freeEnergy = planeFldM_lim e :=
  (planeFldM_tendsto_rat e).limUnder_eq

/-! ### Support and top coefficients -/

/-- `planeFldM_lim (q^a u^m)` vanishes unless `m ≥ 2` and `a ≤ d(m)`. -/
theorem planeFldM_lim_eq_zero {e : Fin 2 →₀ ℕ} (he : ¬(2 ≤ e 1 ∧ e 0 ≤ lowT_d (e 1))) :
    planeFldM_lim e = 0 :=
  Finset.sum_eq_zero fun T₀ _ ↦ lowTM_coeff_w_eq_zero_of_not T₀ he

/-- At the top exponent `(d(m), m)` every normalised cluster of nonzero weight lies in the plane
`x = 0` (it is a balanced rectangle in one plane, `lowT_allSet_eq_iff`), so the two-dimensional
limit is the three-dimensional one: `1` for even `m`, `2` for odd `m`. -/
theorem planeFldM_lim_top (m : ℕ) (hm : 2 ≤ m) :
    planeFldM_lim (lowT_mono (lowT_d m) m) = if Even m then 1 else 2 := by
  rw [← lowTM_lim_top m hm, planeFldM_lim, lowTM_lim]
  refine Finset.sum_filter_of_ne fun T₀ hT₀ hne ↦ ?_
  have he0 : lowT_mono (lowT_d m) m 0 = lowT_d (lowT_mono (lowT_d m) m 1) := by simp
  have he1 : 2 ≤ lowT_mono (lowT_d m) m 1 := by simp [hm]
  rw [lowTM_coeff_w_top T₀ he1 he0] at hne
  have hT := (ite_ne_right_iff.1 hne).1
  obtain ⟨hA, hB⟩ := lowTM_mono_inj.1 hT.2
  obtain ⟨x₀, y₀, z₀, a, b, -, rfl⟩ := (lowT_allSet_eq_iff T₀ hT.1).1 (by rw [hA, hB])
  obtain ⟨v, hv, hv0⟩ := (Finset.mem_filter.1 hT₀).2 0
  intro x hx
  rw [(lowTM_mem_prect.1 hx).1, ← (lowTM_mem_prect.1 hv).1, hv0]

end Ising3D
