import Ising.Shared.Criticality.MeanField.Main
import Ising.Shared.Criticality.Magnetization.MagContinuity

/-!
# The magnetization has no analytic continuation through the critical activity

Let `u_c = e^{-4β_c}` and `M(u)` the spontaneous magnetization in the variable `u = e^{-4β}`.

* `magAssembly_sq_ge`: the mean-field bound `M(β)² ≥ 1 - β_c / β` in the form
  `(β - β_c) / β ≤ M(β)²` for `β > β_c`;
* `magAssembly_activity_sq_ge`: in the variable `u`, for `e^{-4(β_c + 1)} < u < u_c`,
  `(u_c - u) / (4 u_c (β_c + 1)) ≤ M(u)²` (use `u_c - u ≤ 4 u_c (β - β_c)` and `β < β_c + 1`);
* `magAssembly_no_analytic_extension`: no function analytic near `[0, u_c]` agrees on
  `[0, u_c)` with a function equal to `M` on `(0, u_c)`. Such an extension `g'` would vanish
  at `u_c` by continuity of the magnetization at the critical point
  (`tendsto_magnetizationOfActivity_criticalActivity`), so `|g'(u)| ≤ K (u_c - u)` near `u_c`,
  whereas `g'(u)² = M(u)² ≥ κ (u_c - u)` with `κ > 0` to the left of `u_c`.

This is the singularity hypothesis of `not_isDFinite_of_transcendental_singularity`.
-/

open Filter Topology

namespace Ising3D

/-- The magnetization in the variable `u = e^{-4β}`, evaluated at `e^{-4β}`, is `M(β)`. -/
theorem magAssembly_activity_exp (β : ℝ) :
    magnetizationOfActivity (Real.exp (-4 * β)) = spontaneousMagnetization β := by
  rw [magnetizationOfActivity, Real.log_exp]
  congr 1
  ring

/-- The mean-field bound above the critical coupling: `(β - β_c) / β ≤ M(β)²` for
`β > β_c`. -/
theorem magAssembly_sq_ge {β : ℝ} (hβ : criticalCoupling < β) :
    (β - criticalCoupling) / β ≤ spontaneousMagnetization β ^ 2 := by
  have h := spontaneousMagnetization_sq_ge hβ.le
  have hβ0 : 0 < β := criticalCoupling_pos.trans hβ
  rwa [sub_div, div_self hβ0.ne']

/-- The mean-field bound in the low-temperature variable: for
`e^{-4(β_c + 1)} < u < u_c = e^{-4β_c}`,
`(u_c - u) / (4 u_c (β_c + 1)) ≤ M(u)²`. -/
theorem magAssembly_activity_sq_ge {u : ℝ}
    (hu1 : Real.exp (-4 * (criticalCoupling + 1)) < u)
    (hu2 : u < Real.exp (-4 * criticalCoupling)) :
    (Real.exp (-4 * criticalCoupling) - u) /
        (4 * Real.exp (-4 * criticalCoupling) * (criticalCoupling + 1)) ≤
      magnetizationOfActivity u ^ 2 := by
  have hc := criticalCoupling_pos
  have hu0 : 0 < u := (Real.exp_pos _).trans hu1
  have huc : 0 < Real.exp (-4 * criticalCoupling) := Real.exp_pos _
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = -Real.log u / 4 := ⟨_, rfl⟩
  have hβu : u = Real.exp (-4 * β) := by
    rw [hβ, show -4 * (-Real.log u / 4) = Real.log u by ring, Real.exp_log hu0]
  have hβ1 : criticalCoupling < β := by
    have h := Real.log_lt_log hu0 hu2
    rw [Real.log_exp] at h
    rw [hβ]
    linarith
  have hβ2 : β < criticalCoupling + 1 := by
    have h := Real.log_lt_log (Real.exp_pos _) hu1
    rw [Real.log_exp] at h
    rw [hβ]
    linarith
  have hβ0 : 0 < β := hc.trans hβ1
  have hM : magnetizationOfActivity u = spontaneousMagnetization β := by
    rw [magnetizationOfActivity, hβ]
  rw [hM]
  refine le_trans ?_ (magAssembly_sq_ge hβ1)
  -- `u_c - u ≤ 4 u_c (β - β_c)`
  have hexp : Real.exp (-4 * β) =
      Real.exp (-4 * criticalCoupling) * Real.exp (-4 * (β - criticalCoupling)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : -4 * (β - criticalCoupling) + 1 ≤ Real.exp (-4 * (β - criticalCoupling)) :=
    Real.add_one_le_exp _
  have h2 : Real.exp (-4 * criticalCoupling) - u ≤
      4 * Real.exp (-4 * criticalCoupling) * (β - criticalCoupling) := by
    rw [hβu, hexp]
    nlinarith
  have hd : 0 < 4 * Real.exp (-4 * criticalCoupling) * (criticalCoupling + 1) := by positivity
  rw [div_le_div_iff₀ hd hβ0]
  have h3 : 0 ≤ β - criticalCoupling := (sub_pos.2 hβ1).le
  have h4 : (Real.exp (-4 * criticalCoupling) - u) * β ≤
      4 * Real.exp (-4 * criticalCoupling) * (β - criticalCoupling) * β :=
    mul_le_mul_of_nonneg_right h2 hβ0.le
  have h5 : 4 * Real.exp (-4 * criticalCoupling) * (β - criticalCoupling) * β ≤
      4 * Real.exp (-4 * criticalCoupling) * (β - criticalCoupling) *
        (criticalCoupling + 1) :=
    mul_le_mul_of_nonneg_left hβ2.le (by positivity)
  linarith

/-- **The magnetization cannot be continued analytically through `u_c`.** If `g = M` on
`(0, u_c)`, `u_c = e^{-4β_c}`, then no function analytic near `[0, u_c]` agrees with `g` on
`[0, u_c)`: by continuity of `M` at the critical point such a function would vanish at `u_c`,
hence be `O(u_c - u)`, contradicting the mean-field bound `M(u)² ≥ κ (u_c - u)`. -/
theorem magAssembly_no_analytic_extension (g : ℝ → ℝ)
    (hgM : ∀ u ∈ Set.Ioo 0 (Real.exp (-4 * criticalCoupling)),
      g u = magnetizationOfActivity u) :
    ¬ ∃ g' : ℝ → ℝ, AnalyticOnNhd ℝ g' (Set.Icc 0 (Real.exp (-4 * criticalCoupling))) ∧
      Set.EqOn g' g (Set.Ico 0 (Real.exp (-4 * criticalCoupling))) := by
  rintro ⟨g', hg', heq⟩
  have hc := criticalCoupling_pos
  have huc : 0 < Real.exp (-4 * criticalCoupling) := Real.exp_pos _
  have hA : AnalyticAt ℝ g' (Real.exp (-4 * criticalCoupling)) := hg' _ ⟨huc.le, le_rfl⟩
  have heqM : ∀ᶠ u in 𝓝[<] (Real.exp (-4 * criticalCoupling)),
      g' u = magnetizationOfActivity u := by
    filter_upwards [Ioo_mem_nhdsLT huc] with u hu
    rw [heq ⟨hu.1.le, hu.2⟩, hgM u hu]
  -- the extension vanishes at `u_c`
  have hzero : g' (Real.exp (-4 * criticalCoupling)) = 0 :=
    tendsto_nhds_unique (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((tendsto_magnetizationOfActivity_criticalActivity.mono_left
        nhdsWithin_le_nhds).congr' (heqM.mono fun _ h ↦ h.symm))
  -- hence it is `O(u_c - u)`
  obtain ⟨K, hK0, hK⟩ := hA.differentiableAt.hasDerivAt.isBigO_sub.exists_pos
  have hbound : ∀ᶠ u in 𝓝[<] (Real.exp (-4 * criticalCoupling)),
      |g' u| ≤ K * |u - Real.exp (-4 * criticalCoupling)| := by
    filter_upwards [hK.bound.filter_mono nhdsWithin_le_nhds] with u hu
    rwa [hzero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hu
  -- the mean-field bound to the left of `u_c`
  have hlow : Real.exp (-4 * (criticalCoupling + 1)) < Real.exp (-4 * criticalCoupling) :=
    Real.exp_lt_exp.2 (by linarith)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = 1 / (4 * Real.exp (-4 * criticalCoupling) * (criticalCoupling + 1)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hnear : Real.exp (-4 * criticalCoupling) - κ / K ^ 2 <
      Real.exp (-4 * criticalCoupling) := by
    have : 0 < κ / K ^ 2 := by positivity
    linarith
  have hev1 : ∀ᶠ u in 𝓝[<] (Real.exp (-4 * criticalCoupling)), u ∈ Set.Ioo
      (Real.exp (-4 * (criticalCoupling + 1))) (Real.exp (-4 * criticalCoupling)) :=
    Ioo_mem_nhdsLT hlow
  have hev2 : ∀ᶠ u in 𝓝[<] (Real.exp (-4 * criticalCoupling)), u ∈ Set.Ioo
      (Real.exp (-4 * criticalCoupling) - κ / K ^ 2) (Real.exp (-4 * criticalCoupling)) :=
    Ioo_mem_nhdsLT hnear
  obtain ⟨u, ⟨⟨hu1, hu2⟩, hu4⟩, hu5⟩ := (((hev1.and hev2).and heqM).and hbound).exists
  have hmf := magAssembly_activity_sq_ge hu1.1 hu1.2
  have hd0 : 0 < Real.exp (-4 * criticalCoupling) - u := sub_pos.2 hu1.2
  have hmf' : κ * (Real.exp (-4 * criticalCoupling) - u) ≤ g' u ^ 2 := by
    rw [hu4, hκ, one_div, inv_mul_eq_div]
    exact hmf
  have habs : |u - Real.exp (-4 * criticalCoupling)| = Real.exp (-4 * criticalCoupling) - u := by
    rw [abs_sub_comm, abs_of_pos hd0]
  rw [habs] at hu5
  have hsq : g' u ^ 2 ≤ (K * (Real.exp (-4 * criticalCoupling) - u)) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le (g' u)]) ((le_abs_self _).trans hu5)
  have hsmall : K ^ 2 * (Real.exp (-4 * criticalCoupling) - u) < κ := by
    have h := hu2.1
    have hK2 : 0 < K ^ 2 := by positivity
    have h' : Real.exp (-4 * criticalCoupling) - u < κ / K ^ 2 := by linarith
    rw [lt_div_iff₀ hK2] at h'
    linarith
  nlinarith

end Ising3D
