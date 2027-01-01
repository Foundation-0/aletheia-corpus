import Ising.Shared.MagneticField.General.GasBasic
import Ising.Shared.LowTemperature.Expansion.GasLimit

/-!
# The general model in a field: cluster locality and the coefficient limit

Write `X(T) = Ξ(T) - 1`. A monomial of `X(T)^k` with `μ`-exponent `n` comes from an ordered tuple
of nonempty minus sets with `n` sites in total, so on the subsets of a fixed set
`T' ↦ [x^e] X(T')^k` is a combination of the indicators `T' ↦ [U ⊆ T']` with `|U| ≤ e_0`, and
the cluster weight of `T` has no `x^e` term unless `|T| ≤ e_0`. With the slab argument a cluster
with a nonzero `x^e` term spans fewer than `e_0` levels in each direction.

Grouping `[x^e] log Ξ_L = Σ_{T ⊆ Λ_L} [x^e] w(T)` by translation class (`lowTM_sum_powerset_box`)
with `N_L(T₀) = lowTM_place T₀ L` placements of the normalised cluster `T₀ ∈ normClusters e_0`
and `N_L(T₀) / L³ → 1` (`lowTM_tendsto_place`) gives
`L^{-3} [x^e] log Ξ_L → Σ_{T₀} [x^e] w(T₀) =: genFldM_lim e`, the coefficient of
`genFld_freeEnergy`.
-/

open Filter Topology

namespace Ising3D

/-! ### Site locality -/

/-- On the subsets of `T`, `T' ↦ [x^e] (Ξ(T') - 1)` has site-degree `≤ e_0`: it counts the
nonempty minus sets `S ⊆ T'` of exponent `e`, and `|S| = e_0`. -/
theorem genFldM_lowDeg_ser_sub_one (T : Finset Site) (e : Fin 4 →₀ ℕ) :
    ∃ f ∈ siteLowDegree (e 0), ∀ T' ⊆ T,
      ((MvPowerSeries.coeff e (genFldM_ser T' - 1) : ℚ) : ℝ) = f T' := by
  refine ⟨∑ S ∈ T.powerset, if S.Nonempty ∧ genFld_expo S = e then
      (fun T' ↦ if S ⊆ T' then 1 else 0) else 0,
    Submodule.sum_mem _ fun S _ ↦ ?_, fun T' hT' ↦ ?_⟩
  · split_ifs with hS
    · refine Submodule.subset_span ⟨S, ?_, rfl⟩
      rw [← hS.2, genFldM_expo_zero]
    · exact Submodule.zero_mem _
  · rw [genFldM_coeff_ser_sub_one, Finset.sum_apply]
    rw [← Finset.sum_subset (Finset.powerset_mono.2 hT') fun S _ hS ↦ by
      split_ifs <;> simp [Finset.mem_powerset.not.1 hS]]
    push_cast
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    split_ifs <;> simp_all [Finset.mem_powerset.1 hS]

/-- On the subsets of `T`, `T' ↦ [x^e] (Ξ(T') - 1)^k` has site-degree `≤ e_0`. -/
theorem genFldM_lowDeg_pow (T : Finset Site) (k : ℕ) :
    ∀ e : Fin 4 →₀ ℕ, ∃ f ∈ siteLowDegree (e 0), ∀ T' ⊆ T,
      ((MvPowerSeries.coeff e ((genFldM_ser T' - 1) ^ k) : ℚ) : ℝ) = f T' := by
  induction k with
  | zero =>
    intro e
    refine ⟨(if e = 0 then 1 else 0) • fun T' ↦ if (∅ : Finset Site) ⊆ T' then 1 else 0,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp, rfl⟩), fun T' _ ↦ ?_⟩
    simp only [pow_zero, MvPowerSeries.coeff_one, Pi.smul_apply, Finset.empty_subset,
      ↓reduceIte, smul_eq_mul, mul_one]
    split_ifs <;> simp
  | succ k ih =>
    intro e
    choose F hF hFH using ih
    choose g hg hgH using genFldM_lowDeg_ser_sub_one T
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, F p.1 * g p.2,
      Submodule.sum_mem _ fun p hp ↦ ?_, fun T' hT' ↦ ?_⟩
    · have he : p.1 0 + p.2 0 = e 0 := by
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, Finsupp.add_apply]
      exact he ▸ mul_mem_siteLowDegree (hF _) (hg _)
    · rw [pow_succ, MvPowerSeries.coeff_mul, Finset.sum_apply]
      push_cast
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hFH _ T' hT', hgH _ T' hT', Pi.mul_apply]

/-- **Cluster locality.** The cluster weight of `T` has no `x^e` term when `e_0 < |T|`. -/
theorem genFldM_coeff_w_eq_zero_of_card (T : Finset Site) (e : Fin 4 →₀ ℕ)
    (h : e 0 < T.card) : MvPowerSeries.coeff e (genFldM_w T) = 0 := by
  choose F hF hFH using genFldM_lowDeg_pow T
  have hmem : (∑ k ∈ Finset.range (e.degree + 1),
      ((PowerSeries.coeff k (PowerSeries.log ℚ) : ℚ) : ℝ) • F k e) ∈ siteLowDegree (e 0) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hF k e)
  have h0 := sum_powerset_neg_one_pow_mul_eq_zero_of_siteLowDegree hmem h
  have key : ((MvPowerSeries.coeff e (genFldM_w T) : ℚ) : ℝ) = 0 := by
    rw [← h0, genFldM_w, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun T' hT' ↦ ?_
    rw [map_smul, smul_eq_mul, genFldM_coeff_log, Finset.sum_apply]
    simp only [smul_eq_mul, Pi.smul_apply]
    push_cast
    simp only [hFH _ _ T' (Finset.mem_powerset.1 hT')]
  exact_mod_cast key

/-- If the cluster weight of `T` has a nonzero `x^e` term, any two sites of `T` differ by less
than `e_0` in each coordinate. -/
theorem genFldM_w_extent (T : Finset Site) (e : Fin 4 →₀ ℕ)
    (h : MvPowerSeries.coeff e (genFldM_w T) ≠ 0) (d : Fin 3) (x y : Site)
    (hx : x ∈ T) (hy : y ∈ T) : |x d - y d| < (e 0 : ℤ) := by
  have hT : genFldM_w T ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
  have hcard : T.card ≤ e 0 := by
    by_contra hlt
    exact h (genFldM_coeff_w_eq_zero_of_card T e (not_le.mp hlt))
  have key : ∀ u ∈ T, ∀ w ∈ T, w d - u d < e 0 := by
    intro u hu w hw
    have hsub : Finset.Icc (u d) (w d) ⊆ T.image fun z ↦ z d := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      rcases hc.2.lt_or_eq with hlt | heq
      · obtain ⟨z, hz, hzc⟩ := genFldM_exists_mem_level hT d hu hw hc.1 hlt
        exact Finset.mem_image.mpr ⟨z, hz, hzc⟩
      · exact Finset.mem_image.mpr ⟨w, hw, heq.symm⟩
    have h₁ := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Int.card_Icc] at h₁
    omega
  have k₁ := key x hx y hy
  have k₂ := key y hy x hx
  rw [abs_lt]
  constructor <;> omega

/-! ### The coefficient limit -/

/-- The limit coefficient `Σ_{T₀ ∈ normClusters e_0} [x^e] w(T₀)`. -/
noncomputable def genFldM_lim (e : Fin 4 →₀ ℕ) : ℚ :=
  ∑ T₀ ∈ normClusters (e 0), MvPowerSeries.coeff e (genFldM_w T₀)

/-- `[x^e] log Ξ_L = Σ_{T₀ ∈ normClusters e_0} N_L(T₀) [x^e] w(T₀)`. -/
theorem genFldM_coeff_logXi_eq (e : Fin 4 →₀ ℕ) (L : ℕ) :
    MvPowerSeries.coeff e (genFld_logXi L) = ∑ T₀ ∈ normClusters (e 0),
      (lowTM_place T₀ L : ℚ) * MvPowerSeries.coeff e (genFldM_w T₀) := by
  rw [genFldM_logXi_eq_sum, map_sum]
  exact lowTM_sum_powerset_box (fun T ↦ MvPowerSeries.coeff e (genFldM_w T)) _ _
    (fun T a ↦ by simp only [genFldM_w_image_add]) (by simp only [genFldM_w_empty, map_zero])
    fun T hT d x hx y hy ↦ genFldM_w_extent T e hT d x y hx hy

/-- `L^{-3} [x^e] log Ξ_L → genFldM_lim e` in `ℝ`. -/
theorem genFldM_tendsto_real (e : Fin 4 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ ((MvPowerSeries.coeff e (genFld_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ))
      atTop (𝓝 ((genFldM_lim e : ℚ) : ℝ)) := by
  have h : Tendsto (fun L : ℕ ↦ ∑ T₀ ∈ normClusters (e 0),
      (lowTM_place T₀ L : ℝ) / (L : ℝ) ^ 3 * ((MvPowerSeries.coeff e (genFldM_w T₀) : ℚ) : ℝ))
      atTop (𝓝 (∑ T₀ ∈ normClusters (e 0),
        1 * ((MvPowerSeries.coeff e (genFldM_w T₀) : ℚ) : ℝ))) :=
    tendsto_finsetSum _ fun T₀ hT₀ ↦ (lowTM_tendsto_place _ hT₀).mul_const _
  simp only [one_mul] at h
  rw [genFldM_lim]
  push_cast
  refine h.congr fun L ↦ ?_
  rw [genFldM_coeff_logXi_eq]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun T₀ _ ↦ by ring

/-- `L^{-3} [x^e] log Ξ_L → genFldM_lim e` in `ℚ`. -/
theorem genFldM_tendsto_rat (e : Fin 4 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ MvPowerSeries.coeff e (genFld_logXi L) / (L : ℚ) ^ 3) atTop
      (𝓝 (genFldM_lim e)) :=
  Rat.isEmbedding_coe_real.tendsto_nhds_iff.2 (genFldM_tendsto_real e)

/-- The coefficients of the formal reduced pressure are the limits `genFldM_lim e`. -/
theorem genFldM_coeff_freeEnergy (e : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff e genFld_freeEnergy = genFldM_lim e :=
  (genFldM_tendsto_rat e).limUnder_eq

end Ising3D
