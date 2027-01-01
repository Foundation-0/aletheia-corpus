import Ising.Shared.Pressure.Anisotropic.Lattice
import Ising.Shared.Consequences.Correlations.LeeYang

/-!
# The anisotropic Mayer coefficients and the pressure in a field (stages B2–B4)

For couplings `K i ≥ 0`:

* **B2** `anisoBS_mayerCoeff_spec`: the coefficientwise box limits `J_n(K)` exist, `J_0 = 0`,
  `|J_n| ≤ 1/n`, and `Σ_n J_n xⁿ = Ψ(K, h) - S - h` at `x = e^{-2h} ∈ (0, 1)`,
  `S = K 0 + K 1 + K 2`;
* **B3** `anisoBS_fieldSeries_eq_pressure`: `Ψ(K, h) = S + h + Σ_{n ≥ 1} J_n e^{-2hn}` for
  `h > 0`;
* **B4** `anisoBS_fieldSeries_bounds`: `Ψ(K, h) - h ≤ Ψ(K, 0) ≤ Ψ(K, h)` for `h > 0`.

The route is that of `MayerLimit.lean`: the pressure exists for all couplings
(`tendsto_pressure`), the finite-volume series converge on `[0, 1)` with coefficients bounded by
`1/n` (Lee–Yang), and pointwise convergence of such series forces coefficientwise convergence
(`exists_tendsto_coeff_of_tendsto_tsum`). The bond energy per site of a box tends to `S`
(`anisoBS_tendsto_sum_bonds_box_div`).
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

/-- The total coupling of the bonds of a box, by direction: in direction `d` there are as many
bonds as sites in the box with side `L d` shortened by one. -/
theorem anisoBS_sum_bonds_box (L : Fin 3 → ℕ) (K : Fin 3 → ℝ) :
    ∑ b ∈ bonds (box L), K b.2 =
      ∑ d : Fin 3, K d * ((∏ i, (L i - if i = d then 1 else 0) : ℕ) : ℝ) := by
  rw [bonds, Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_filter]
  dsimp only
  rw [Finset.sum_const, filter_box_add_unitVec, card_box_eq_prod, nsmul_eq_mul, mul_comm]

/-- The bond energy per site of a box tends to `K 0 + K 1 + K 2` as all sides tend to
infinity. -/
theorem anisoBS_tendsto_sum_bonds_box_div (K : Fin 3 → ℝ) :
    Tendsto (fun L : Fin 3 → ℕ ↦
      (∑ b ∈ bonds (box L), K b.2) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (K 0 + K 1 + K 2)) := by
  have hd : ∀ d : Fin 3, Tendsto (fun L : Fin 3 → ℕ ↦
      ((∏ i, (L i - if i = d then 1 else 0) : ℕ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ))
      atTop (𝓝 1) := by
    intro d
    have h : ∀ i : Fin 3, Tendsto (fun L : Fin 3 → ℕ ↦
        ((L i - if i = d then 1 else 0 : ℕ) : ℝ) / (L i : ℝ)) atTop (𝓝 1) :=
      fun i ↦ (tendsto_natSub_div_self_real _).comp
        (tendsto_atTop_atTop.2 fun n ↦ ⟨fun _ ↦ n, fun _ hL ↦ hL i⟩)
    have h3 := tendsto_finsetProd (Finset.univ : Finset (Fin 3)) fun i _ ↦ h i
    rw [Finset.prod_const_one] at h3
    refine h3.congr fun L ↦ ?_
    rw [← card_box L, card_box_eq_prod, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
  have h1 : Tendsto (fun L : Fin 3 → ℕ ↦ ∑ d, K d *
      (((∏ i, (L i - if i = d then 1 else 0) : ℕ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ))) atTop
      (𝓝 (∑ d, K d * 1)) :=
    tendsto_finsetSum _ fun d _ ↦ (hd d).const_mul _
  have e : ∑ d, K d * 1 = K 0 + K 1 + K 2 := by
    rw [Fin.sum_univ_three]
    ring
  rw [e] at h1
  refine h1.congr fun L ↦ ?_
  rw [anisoBS_sum_bonds_box, Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ ↦ (mul_div_assoc _ _ _).symm

/-- For `K i ≥ 0` and `0 < x < 1`, the normalised series `N⁻¹ Σ_n c_n xⁿ` of a box tends to
`Ψ(K, h) - S - h` with `x = e^{-2h}`. -/
theorem anisoBS_tendsto_tsum_gasLogCoeff_div (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (x : ℝ)
    (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun L : Fin 3 → ℕ ↦
        ∑' n : ℕ, anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ) * x ^ n) atTop
      (𝓝 (pressure K (-(Real.log x) / 2) - (K 0 + K 1 + K 2) + Real.log x / 2)) := by
  set hx : ℝ := -(Real.log x) / 2 with hhx
  have hexp : Real.exp (-2 * hx) = x := by
    rw [hhx, show -2 * (-Real.log x / 2) = Real.log x by ring, Real.exp_log hx0]
  have key : ∀ L : Fin 3 → ℕ, 1 ≤ L 0 * L 1 * L 2 →
      ∑' n : ℕ, anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ) * x ^ n =
        Real.log (partitionFn (box L) K hx) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
          (∑ b ∈ bonds (box L), K b.2) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) - hx := by
    intro L hL
    set N : ℝ := ((L 0 * L 1 * L 2 : ℕ) : ℝ) with hN
    have hNpos : 0 < N := by rw [hN]; exact_mod_cast hL
    have hcard : ((box L).card : ℝ) = N := by rw [hN, card_box]
    have hs := (anisoBS_hasSum_gasLogCoeff (box L) K hK hx0.le hx1).div_const N
    have hs' : HasSum (fun n : ℕ ↦ anisoBS_gasLogCoeff (box L) K n / N * x ^ n)
        (Real.log ((anisoBS_gasPoly (box L) K).eval x) / N) := by
      convert hs using 1
      funext n
      ring
    rw [hs'.tsum_eq]
    have hZ := anisoBS_partitionFn_eq_gasPoly (box L) K hx
    rw [hexp] at hZ
    have hpoly : (anisoBS_gasPoly (box L) K).eval x ≠ 0 :=
      (anisoBS_gasPoly_eval_pos (box L) K hx0.le).ne'
    rw [hZ, Real.log_mul (Real.exp_pos _).ne' hpoly, Real.log_exp, hcard]
    field_simp
    ring
  have hev : ∀ᶠ L : Fin 3 → ℕ in atTop,
      Real.log (partitionFn (box L) K hx) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
          (∑ b ∈ bonds (box L), K b.2) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) - hx =
        ∑' n : ℕ, anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ) * x ^ n := by
    filter_upwards [eventually_ge_atTop (fun _ ↦ 1)] with L hL
    refine (key L ?_).symm
    have h0 : 1 ≤ L 0 := hL 0
    have h1 : 1 ≤ L 1 := hL 1
    have h2 : 1 ≤ L 2 := hL 2
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine Tendsto.congr' hev ?_
  have hlim := ((tendsto_pressure K hx).sub (anisoBS_tendsto_sum_bonds_box_div K)).sub_const hx
  convert hlim using 2
  rw [hhx]
  ring

/-- **Stage B2 (Mayer coefficients exist, Lee–Yang bound, field series).** For `K i ≥ 0`: the
coefficientwise box limits exist, `J_0 = 0`, `|J_n| ≤ 1/n`, and `Σ_n J_n xⁿ` is the normalised
pressure at `x = e^{-2h}`, `0 < x < 1`. -/
theorem anisoBS_mayerCoeff_spec (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    (∀ n : ℕ, Tendsto (fun L : Fin 3 → ℕ ↦
        anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
        (𝓝 (anisoBS_mayerCoeff n K))) ∧
      anisoBS_mayerCoeff 0 K = 0 ∧ (∀ n : ℕ, 1 ≤ n → |anisoBS_mayerCoeff n K| ≤ 1 / n) ∧
      ∀ x : ℝ, 0 < x → x < 1 → HasSum (fun n : ℕ ↦ anisoBS_mayerCoeff n K * x ^ n)
        (pressure K (-(Real.log x) / 2) - (K 0 + K 1 + K 2) + Real.log x / 2) := by
  have hb : ∀ (L : Fin 3 → ℕ) (n : ℕ), 1 ≤ n →
      |anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)| ≤ 1 / n := by
    intro L n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rcases (Nat.cast_nonneg (α := ℝ) (L 0 * L 1 * L 2)).eq_or_lt with hN | hN
    · rw [← hN, div_zero, abs_zero]
      positivity
    · rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
      have := anisoBS_abs_gasLogCoeff_le (box L) K hK n hn
      rw [card_box] at this
      calc |anisoBS_gasLogCoeff (box L) K n| ≤ ((L 0 * L 1 * L 2 : ℕ) : ℝ) / n := this
        _ = 1 / n * ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by ring
  obtain ⟨b, hlim, hb0, hbb, hsum⟩ := exists_tendsto_coeff_of_tendsto_tsum
    (atTop : Filter (Fin 3 → ℕ))
    (fun L n ↦ anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ))
    (fun x ↦ pressure K (-(Real.log x) / 2) - (K 0 + K 1 + K 2) + Real.log x / 2)
    (fun L ↦ by simp [anisoBS_gasLogCoeff_zero]) hb
    (fun x hx0 hx1 ↦ anisoBS_tendsto_tsum_gasLogCoeff_div K hK x hx0 hx1)
  have heq : ∀ n : ℕ, anisoBS_mayerCoeff n K = b n := fun n ↦ (hlim n).limUnder_eq
  refine ⟨fun n ↦ ?_, ?_, fun n hn ↦ ?_, fun x hx0 hx1 ↦ ?_⟩
  · rw [heq n]
    exact hlim n
  · rw [heq 0, hb0]
  · rw [heq n]
    exact hbb n hn
  · simp_rw [heq]
    exact hsum x hx0 hx1

/-- For `K i ≥ 0` the anisotropic Mayer coefficient is a genuine limit over boxes. -/
theorem anisoBS_tendsto_mayerCoeff (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (n : ℕ) :
    Tendsto (fun L : Fin 3 → ℕ ↦
      anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (anisoBS_mayerCoeff n K)) :=
  (anisoBS_mayerCoeff_spec K hK).1 n

/-- Lee–Yang bound on the anisotropic Mayer coefficients: `|J_n(K)| ≤ 1/n`. -/
theorem anisoBS_abs_mayerCoeff_le (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (n : ℕ) (hn : 1 ≤ n) :
    |anisoBS_mayerCoeff n K| ≤ 1 / n :=
  (anisoBS_mayerCoeff_spec K hK).2.2.1 n hn

/-- For `K i ≥ 0` and `0 < z < 1` the Mayer series (without its vanishing constant term) sums
to `Ψ(K, h) - S - h` at `h = -(log z)/2`. -/
theorem anisoBS_hasSum_mayerSeries (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (z : ℝ) (hz0 : 0 < z)
    (hz1 : z < 1) :
    HasSum (fun n : ℕ ↦ anisoBS_mayerCoeff (n + 1) K * z ^ (n + 1))
      (pressure K (-(Real.log z) / 2) - (K 0 + K 1 + K 2) + Real.log z / 2) := by
  obtain ⟨-, h0, -, hsum⟩ := anisoBS_mayerCoeff_spec K hK
  have h2 := (hasSum_nat_add_iff' 1).2 (hsum z hz0 hz1)
  simpa only [Finset.range_one, Finset.sum_singleton, h0, zero_mul, sub_zero] using h2

/-- **Stage B3 (AOO-v2 §10 field form).** In every field `h > 0` the pressure is the field
series. -/
theorem anisoBS_fieldSeries_eq_pressure (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ)
    (hh : 0 < h) : anisoBS_fieldSeries K h = pressure K h := by
  set x : ℝ := Real.exp (-2 * h) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hs' := anisoBS_hasSum_mayerSeries K hK x hx0 hx1
  rw [hx, Real.log_exp, show -(-2 * h) / 2 = h by ring] at hs'
  have hterm : ∀ n : ℕ, Real.exp (-2 * h * ((n : ℝ) + 1)) = Real.exp (-2 * h) ^ (n + 1) := by
    intro n
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  unfold anisoBS_fieldSeries
  simp_rw [hterm]
  rw [hs'.tsum_eq]
  ring

/-- `Ψ(K, 0) ≤ Ψ(K, h)` for all couplings and every real field (spin-flip symmetry and
`cosh ≥ 1`). -/
theorem anisoBS_pressure_zero_le_pressure_field (K : Fin 3 → ℝ) (h : ℝ) :
    pressure K 0 ≤ pressure K h := by
  refine le_of_tendsto_of_tendsto' (tendsto_pressure K 0) (tendsto_pressure K h) fun L ↦ ?_
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (partitionFn_pos _ _ _) (partitionFn_zero_field_le _ _ _))
    (Nat.cast_nonneg _)

/-- `Ψ(K, h) - h ≤ Ψ(K, 0)` for all couplings and `h ≥ 0`. -/
theorem anisoBS_pressure_field_sub_le (K : Fin 3 → ℝ) (h : ℝ) (hh : 0 ≤ h) :
    pressure K h - h ≤ pressure K 0 := by
  refine le_of_tendsto_of_tendsto' ((tendsto_pressure K h).sub_const h)
    (tendsto_pressure K 0) fun L ↦ ?_
  set N : ℝ := ((L 0 * L 1 * L 2 : ℕ) : ℝ)
  have hcard : ((box L).card : ℝ) = N := by
    rw [card_box]
  have hlog : Real.log (partitionFn (box L) K h) ≤
      h * N + Real.log (partitionFn (box L) K 0) := by
    rw [← hcard, ← Real.log_exp (h * _), ← Real.log_mul (Real.exp_pos _).ne'
      (partitionFn_pos _ _ _).ne']
    exact Real.log_le_log (partitionFn_pos _ _ _) (partitionFn_field_le_exp _ _ hh)
  rcases (Nat.cast_nonneg _ : (0 : ℝ) ≤ N).eq_or_lt with hN | hN
  · have hN0 : N = 0 := hN.symm
    rw [hN0, div_zero, div_zero]
    linarith
  · rw [sub_le_iff_le_add, div_add' _ _ _ hN.ne', div_le_div_iff_of_pos_right hN]
    linarith

/-- **Stage B4 (field removal, AOO-v2 §12).** `Ψ(K, h) - h ≤ Ψ(K, 0) ≤ Ψ(K, h)` for `h > 0`. -/
theorem anisoBS_fieldSeries_bounds (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) (hh : 0 < h) :
    anisoBS_fieldSeries K h - h ≤ pressure K 0 ∧ pressure K 0 ≤ anisoBS_fieldSeries K h := by
  rw [anisoBS_fieldSeries_eq_pressure K hK h hh]
  exact ⟨anisoBS_pressure_field_sub_le K h hh.le, anisoBS_pressure_zero_le_pressure_field K h⟩

end Ising3D
