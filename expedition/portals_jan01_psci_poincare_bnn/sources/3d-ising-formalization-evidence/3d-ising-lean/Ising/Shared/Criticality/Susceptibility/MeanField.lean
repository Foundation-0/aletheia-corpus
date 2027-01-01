import Ising.Shared.Criticality.Susceptibility.MeanFieldDeriv
import Ising.Shared.Criticality.Susceptibility.Critical
import Ising.Shared.Criticality.Peierls.Critical

/-!
# The mean-field bound for the susceptibility: `χ(β)⁻¹ ≤ 6 (β_c - β)`

For the nearest-neighbour Ising model on `ℤ³` the susceptibility `χ(β) = Σ_x ⟨σ_0 σ_x⟩_β`
diverges at least as fast as in mean-field theory:

`χ(β) ≥ 1 / (6 (β_c - β))` for `0 < β < β_c`

(`susceptibility_meanField_bound`, stated as `χ(β)⁻¹ ≤ 6 (β_c - β)`), where `6` is the
coordination number of the lattice. The statement is unconditional. The steps are as follows.

* `twoPoint_origin_eq_one`, `one_le_susceptibility`: `⟨σ_0 σ_0⟩_β = 1`, hence `χ(β) ≥ 1` when
  the two-point function is summable.
* `tendsto_suscCube_susceptibility`: the cube susceptibilities `suscCube n β` converge to
  `χ(β)` when the two-point function is summable.
* `susc_meanField_sub_le`: `χ(β₂) - χ(β₁) ≤ 6 χ(β₂)² (β₂ - β₁)` for `0 ≤ β₁ ≤ β₂ < β_c`, the
  limit `n → ∞` of the finite-volume inequality `susc_meanField_suscCube_sub_le`.
* `susc_meanField_deriv_le`: `χ'(β) ≤ 6 χ(β)²` on `(0, β_c)`, where `χ` is analytic
  (`susceptibility_analyticOnNhd`); the derivative is the limit of the difference quotients
  from the left.
* `susceptibility_meanField_bound`: the function `β ↦ χ(β)⁻¹ + 6 β` has derivative
  `-χ'/χ² + 6 ≥ 0` on `(0, β_c)`, so it is nondecreasing there, and it tends to `6 β_c` as
  `β ↑ β_c` because `χ → +∞` (`susceptibility_tendsto_atTop`, with `β_c > 0` from the Peierls
  argument).
-/

open Filter Topology

namespace Ising3D

/-- The two-point function at the origin is `⟨σ_0 σ_0⟩_β = 1`. -/
theorem twoPoint_origin_eq_one (β : ℝ) : twoPoint β 0 = 1 := by
  have h : (fun S : Finset Site ↦ spin S 0 * spin S (0 : Site)) = fun _ ↦ 1 :=
    funext fun S ↦ lebowitzProd_spin_mul_self S 0
  rw [twoPoint, h, gibbsInf]
  simp only [lebowitzProd_gibbs_const_one]
  exact tendsto_const_nhds.limUnder_eq

/-- If the two-point function at `β ≥ 0` is summable, then `χ(β) ≥ 1`: the term `x = 0` of the
sum is `1` and the others are nonnegative. -/
theorem one_le_susceptibility {β : ℝ} (hβ : 0 ≤ β) (hχ : Summable (twoPoint β)) :
    1 ≤ susceptibility β := by
  rw [← twoPoint_origin_eq_one β]
  exact hχ.le_tsum 0 fun x _ ↦ twoPoint_nonneg β hβ x

/-- If the two-point function at `β ≥ 0` is summable, the cube susceptibilities `suscCube n β`
converge to `χ(β)` as `n → ∞`. -/
theorem tendsto_suscCube_susceptibility {β : ℝ} (hβ : 0 ≤ β) (hχ : Summable (twoPoint β)) :
    Tendsto (fun n ↦ suscCube n β) atTop (𝓝 (susceptibility β)) := by
  have h0 : ∀ n : ℕ, (0 : Site) ∈ cube n := fun n ↦ mem_cube_iff_abs_le.2 fun d ↦ by simp
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ Eventually.of_forall fun n ↦ ?_⟩
  · obtain ⟨F, hF⟩ := (hχ.hasSum.eventually (lt_mem_nhds ha)).exists
    obtain ⟨n₀, hn₀⟩ := exists_subset_cube F
    filter_upwards [eventually_ge_atTop n₀, (suscCube_tendsto_sum hβ F).eventually
      (lt_mem_nhds hF)] with n hn hna
    exact hna.trans_le (suscCube_sum_le hβ (hn₀.trans (cube_subset_cube hn)))
  · refine lt_of_le_of_lt ?_ ha
    calc suscCube n β ≤ ∑ u ∈ cube n, twoPoint β (u - 0) :=
          Finset.sum_le_sum fun u hu ↦ suscGibbs_pair_le_twoPoint hβ (h0 n) hu
      _ ≤ susceptibility β := by
          simp only [sub_zero]
          exact hχ.sum_le_tsum _ fun u _ ↦ twoPoint_nonneg β hβ u

/-- **Difference inequality for the susceptibility.** For `0 ≤ β₁ ≤ β₂ < β_c`,
`χ(β₂) - χ(β₁) ≤ 6 χ(β₂)² (β₂ - β₁)`. -/
theorem susc_meanField_sub_le {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
    (h₂ : β₂ < criticalCoupling) :
    susceptibility β₂ - susceptibility β₁ ≤ 6 * susceptibility β₂ ^ 2 * (β₂ - β₁) := by
  have hχ₂ := summable_twoPoint_of_lt_criticalCoupling (h₁.trans h₁₂) h₂
  have hχ₁ := summable_twoPoint_of_lt_criticalCoupling h₁ (h₁₂.trans_lt h₂)
  exact le_of_tendsto' ((tendsto_suscCube_susceptibility (h₁.trans h₁₂) hχ₂).sub
    (tendsto_suscCube_susceptibility h₁ hχ₁)) fun n ↦ susc_meanField_suscCube_sub_le n h₁ h₁₂ hχ₂

/-- On `(0, β_c)` the susceptibility satisfies the differential inequality
`χ'(β) ≤ 6 χ(β)²`. -/
theorem susc_meanField_deriv_le {β : ℝ} (hβ : β ∈ Set.Ioo 0 criticalCoupling) :
    deriv susceptibility β ≤ 6 * susceptibility β ^ 2 := by
  have hd : HasDerivAt susceptibility (deriv susceptibility β) β :=
    (susceptibility_analyticOnNhd β hβ).differentiableAt.hasDerivAt
  have hs : Tendsto (slope susceptibility β) (𝓝[<] β) (𝓝 (deriv susceptibility β)) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun _ hy ↦ ne_of_lt hy)
  refine le_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsLT hβ.1] with x hx
  rw [slope_def_field]
  have h1 := susc_meanField_sub_le hx.1.le hx.2.le hβ.2
  have hpos : 0 < β - x := sub_pos.2 hx.2
  have e : (susceptibility x - susceptibility β) / (x - β) =
      (susceptibility β - susceptibility x) / (β - x) := by
    rw [← neg_sub (susceptibility β), ← neg_sub β x, neg_div_neg_eq]
  rw [e, div_le_iff₀ hpos]
  exact h1

/-- **Mean-field bound for the susceptibility.** For `0 < β < β_c`,
`χ(β)⁻¹ ≤ 6 (β_c - β)`, that is `χ(β) ≥ 1 / (6 (β_c - β))`: the susceptibility of the
three-dimensional Ising model diverges at `β_c` at least as fast as the mean-field one. -/
theorem susceptibility_meanField_bound {β : ℝ} (hβ : β ∈ Set.Ioo 0 criticalCoupling) :
    (susceptibility β)⁻¹ ≤ 6 * (criticalCoupling - β) := by
  set f : ℝ → ℝ := fun b ↦ (susceptibility b)⁻¹ + 6 * b with hf
  have hpos : ∀ b ∈ Set.Ioo 0 criticalCoupling, 0 < susceptibility b := fun b hb ↦
    one_pos.trans_le (one_le_susceptibility hb.1.le
      (summable_twoPoint_of_lt_criticalCoupling hb.1.le hb.2))
  have hderiv : ∀ b ∈ Set.Ioo 0 criticalCoupling,
      HasDerivAt f (-(deriv susceptibility b) / susceptibility b ^ 2 + 6 * 1) b := by
    intro b hb
    have hd := (susceptibility_analyticOnNhd b hb).differentiableAt.hasDerivAt
    exact (hd.inv (hpos b hb).ne').add ((hasDerivAt_id b).const_mul 6)
  have hmono : MonotoneOn f (Set.Ioo 0 criticalCoupling) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 criticalCoupling)
      (fun b hb ↦ (hderiv b hb).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun b hb ↦ (hderiv b hb).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro b hb
      rw [(hderiv b hb).deriv]
      have h1 := susc_meanField_deriv_le hb
      have h2 := hpos b hb
      have h3 : deriv susceptibility b / susceptibility b ^ 2 ≤ 6 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h4 : -deriv susceptibility b / susceptibility b ^ 2 =
          -(deriv susceptibility b / susceptibility b ^ 2) := neg_div _ _
      linarith
  have hlim : Tendsto f (𝓝[<] criticalCoupling) (𝓝 (0 + 6 * criticalCoupling)) := by
    have h1 : Tendsto (fun b ↦ (susceptibility b)⁻¹) (𝓝[<] criticalCoupling) (𝓝 0) :=
      (susceptibility_tendsto_atTop criticalCoupling_pos).inv_tendsto_atTop
    have h2 : Tendsto (fun b : ℝ ↦ 6 * b) (𝓝[<] criticalCoupling) (𝓝 (6 * criticalCoupling)) :=
      ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    exact h1.add h2
  have hle : f β ≤ 0 + 6 * criticalCoupling := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hβ.2] with b hb
    exact hmono hβ ⟨hβ.1.trans hb.1, hb.2⟩ hb.1.le
  simp only [hf] at hle
  linarith

end Ising3D
