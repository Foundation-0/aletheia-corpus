import Ising.Shared.MagneticField.Isotropic.GasDegree
import Ising.Shared.LowTemperature.Expansion.GasLimit

/-!
# The isotropic model in a field: placements, the coefficient limit and the top coefficient

Fix an exponent `e = (n, m)`. The coefficient `c(T) = [μ^n w^m] w(T)` is translation invariant,
vanishes at `∅`, and vanishes unless `T` spans fewer than `n` levels in each direction. Grouping
`[μ^n w^m] log Ξ_L = Σ_{T ⊆ Λ_L} c(T)` by translation class (`lowTM_sum_powerset_box`), with
`N_L(T₀) = lowTM_place T₀ L` placements of the normalised cluster `T₀ ∈ normClusters n` and
`N_L(T₀) / L³ → 1` (`lowTM_tendsto_place`), gives
`L^{-3} [μ^n w^m] log Ξ_L → Σ_{T₀} c(T₀) =: isoFldM_lim e`, the coefficient of
`isoFld_freeEnergy`.

At `e = (k³, 3k²)`, `k ≥ 1`, each `c(T₀)` is `0` or `1` (`isoFldM_coeff_w_top`) and it is `1`
for the cube `[0, k)³`, so the limit coefficient is at least `1`.
-/

open Filter Topology

namespace Ising3D

/-- The limit coefficient `Σ_{T₀ ∈ normClusters n} [x^e] w(T₀)`, `n = e_0`. -/
noncomputable def isoFldM_lim (e : Fin 2 →₀ ℕ) : ℚ :=
  ∑ T₀ ∈ normClusters (e 0), MvPowerSeries.coeff e (isoFldM_w T₀)

/-- `[x^e] log Ξ_L = Σ_{T₀ ∈ normClusters n} N_L(T₀) [x^e] w(T₀)`, `n = e_0`. -/
theorem isoFldM_coeff_logXi_eq (e : Fin 2 →₀ ℕ) (L : ℕ) :
    MvPowerSeries.coeff e (isoFld_logXi L) = ∑ T₀ ∈ normClusters (e 0),
      (lowTM_place T₀ L : ℚ) * MvPowerSeries.coeff e (isoFldM_w T₀) := by
  rw [isoFldM_logXi_eq_sum, map_sum]
  exact lowTM_sum_powerset_box (fun T ↦ MvPowerSeries.coeff e (isoFldM_w T)) _ _
    (fun T a ↦ by simp only [isoFldM_w_image_add]) (by simp only [isoFldM_w_empty, map_zero])
    fun T hT d x hx y hy ↦ isoFldM_w_extent T e hT d x y hx hy

/-- `L^{-3} [x^e] log Ξ_L → isoFldM_lim e` in `ℝ`. -/
theorem isoFldM_tendsto_real (e : Fin 2 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ ((MvPowerSeries.coeff e (isoFld_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ))
      atTop (𝓝 ((isoFldM_lim e : ℚ) : ℝ)) := by
  have h : Tendsto (fun L : ℕ ↦ ∑ T₀ ∈ normClusters (e 0),
      (lowTM_place T₀ L : ℝ) / (L : ℝ) ^ 3 * ((MvPowerSeries.coeff e (isoFldM_w T₀) : ℚ) : ℝ))
      atTop (𝓝 (∑ T₀ ∈ normClusters (e 0),
        1 * ((MvPowerSeries.coeff e (isoFldM_w T₀) : ℚ) : ℝ))) :=
    tendsto_finsetSum _ fun T₀ hT₀ ↦ (lowTM_tendsto_place _ hT₀).mul_const _
  simp only [one_mul] at h
  rw [isoFldM_lim]
  push_cast
  refine h.congr fun L ↦ ?_
  rw [isoFldM_coeff_logXi_eq]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun T₀ _ ↦ by ring

/-- `L^{-3} [x^e] log Ξ_L → isoFldM_lim e` in `ℚ`. -/
theorem isoFldM_tendsto_rat (e : Fin 2 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ MvPowerSeries.coeff e (isoFld_logXi L) / (L : ℚ) ^ 3) atTop
      (𝓝 (isoFldM_lim e)) :=
  Rat.isEmbedding_coe_real.tendsto_nhds_iff.2 (isoFldM_tendsto_real e)

/-- The coefficients of the formal reduced pressure are the limits `isoFldM_lim e`. -/
theorem isoFldM_coeff_freeEnergy (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e isoFld_freeEnergy = isoFldM_lim e :=
  (isoFldM_tendsto_rat e).limUnder_eq

/-- The limit coefficient vanishes unless `n ≥ 1` and `27 n² ≤ m³`. -/
theorem isoFldM_lim_eq_zero {e : Fin 2 →₀ ℕ} (he : ¬(1 ≤ e 0 ∧ 27 * e 0 ^ 2 ≤ e 1 ^ 3)) :
    isoFldM_lim e = 0 :=
  Finset.sum_eq_zero fun T₀ _ ↦ isoFldM_coeff_w_eq_zero_of_not T₀ he

/-- For `k ≥ 1` the cube `[0, k)³` is a normalised cluster of extent `k³`. -/
theorem isoFldM_cube_mem_normClusters {k : ℕ} (hk : 1 ≤ k) :
    lowT_cube k ∈ normClusters (k ^ 3) := by
  have hkk : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun v hv ↦ ?_, fun d ↦ ⟨0, ?_, rfl⟩⟩
  · rw [lowT_cube, mem_box] at hv
    rw [mem_box]
    intro d
    have := hv d
    exact ⟨this.1, this.2.trans_le (by exact_mod_cast hkk)⟩
  · rw [lowT_cube, mem_box]
    intro d
    exact ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hk⟩

/-- **Top coefficient.** For `k ≥ 1` the limit coefficient of `μ^{k³} w^{3k²}` is at least `1`:
it counts the normalised clusters of exponent `(k³, 3k²)`, among them the cube `[0, k)³`. -/
theorem isoFldM_one_le_lim_top {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ isoFldM_lim (lowT_mono (k ^ 3) (3 * k ^ 2)) := by
  have h1 : 1 ≤ lowT_mono (k ^ 3) (3 * k ^ 2) 0 := by
    rw [lowTM_mono_zero]
    exact Nat.one_le_pow _ _ hk
  have htop : 27 * lowT_mono (k ^ 3) (3 * k ^ 2) 0 ^ 2 = lowT_mono (k ^ 3) (3 * k ^ 2) 1 ^ 3 := by
    rw [lowTM_mono_zero, lowTM_mono_one]
    ring
  have hmem : lowT_cube k ∈ (normClusters (lowT_mono (k ^ 3) (3 * k ^ 2) 0)).filter
      fun T₀ ↦ T₀.Nonempty ∧ isoFldM_expo T₀ = lowT_mono (k ^ 3) (3 * k ^ 2) := by
    rw [lowTM_mono_zero]
    refine Finset.mem_filter.2 ⟨isoFldM_cube_mem_normClusters hk, ?_, ?_⟩
    · refine ⟨0, ?_⟩
      rw [lowT_cube, mem_box]
      intro d
      exact ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hk⟩
    · rw [isoFldM_expo, isoFld_cube_card, isoFld_cube_half]
  rw [isoFldM_lim, Finset.sum_congr rfl fun T₀ _ ↦ isoFldM_coeff_w_top T₀ h1 htop,
    Finset.sum_boole]
  exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩

end Ising3D
