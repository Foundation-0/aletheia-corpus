import Ising.Shared.Foundations.CollectedResults
import Ising.PaperI.LowTemperature.UniformLog

/-!
# The uniform finite-volume bound `eq:lt:eq:uniform`

Equation `eq:lt:eq:uniform` of `manuscript/ising_obstructions_combined.tex`: on the closed
polydisc `|Q|, |V| ≤ e^{-24}` the formal logarithm of the partition polynomial `Ξ_L` converges
absolutely, its sum `ℓ` satisfies `exp ℓ = Ξ_L(Q, V)` (so it is the logarithm with the branch
fixed at the origin, where it vanishes), and `|ℓ| ≤ L³/8`, uniformly in `L`.

Proof. Dobrushin's criterion gives zero-freeness of `Ξ_L` on the larger closed polydisc of
radius `e^{-20}` (`CombRLowTUniformLog`), where the formal logarithm therefore converges to a
logarithm of `Ξ_L`. On a complex line through the origin, the degree-`n` part of the formal
logarithm is the `n`-th Taylor coefficient of the logarithm of a zero-free polynomial of degree
`≤ 3L³` (`lowTA_norm_sum_coeff_logXi_line_le`), hence at most `3 L³ θⁿ` in modulus at a point of
the polydisc of radius `θ e^{-20}`. With `θ = e^{-4} ≤ 1/25` and no constant term,
`|ℓ| ≤ Σ_{n ≥ 1} 3 L³ θⁿ = 3 L³ θ/(1 - θ) ≤ L³/8`.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- The degree-`n` part of the formal logarithm of `Ξ_L` at a point of the closed polydisc of
radius `θ e^{-20}` is at most `3 L³ θⁿ` in modulus. -/
theorem combR_lowTU_norm_degree_part_le (L : ℕ) {θ : ℝ} (hθ : 0 < θ) (x : ℂ × ℂ)
    (h1 : ‖x.1‖ ≤ θ * Real.exp (-20)) (h2 : ‖x.2‖ ≤ θ * Real.exp (-20)) (n : ℕ) :
    ‖∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1‖ ≤
      3 * (L : ℝ) ^ 3 * θ ^ n := by
  set l : Fin 2 → ℂ := ![(θ : ℂ)⁻¹ * x.1, (θ : ℂ)⁻¹ * x.2] with hl_def
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hθ.ne'
  have hnorm : ∀ y : ℂ, ‖y‖ ≤ θ * Real.exp (-20) → ‖(θ : ℂ)⁻¹ * y‖ ≤ Real.exp (-20) := by
    intro y hy
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ,
      inv_mul_le_iff₀ hθ]
    exact hy
  have hl : ∀ d, ‖l d‖ ≤ Real.exp (-20) := by
    intro d
    fin_cases d
    · exact hnorm _ h1
    · exact hnorm _ h2
  have h := lowTA_norm_sum_coeff_logXi_line_le L (combR_lowTU_zeroFree L) l hl n
  have heq : ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
      ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1 =
      (θ : ℂ) ^ n * ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * ∏ d, l d ^ e d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.mem_finsuppAntidiag, Fin.sum_univ_two] at he
    rw [← he.1, Fin.prod_univ_two]
    simp only [hl_def, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow,
      inv_pow, pow_add]
    field_simp
  rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ, mul_comm]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hθ.le n)

/-- **Equation `eq:lt:eq:uniform`** (l.1284-1288): on the closed polydisc `|Q|, |V| ≤ e^{-24}`
the formal logarithm of `Ξ_L` converges, its sum is a logarithm of `Ξ_L(Q, V)` (the branch at
the origin) and `|log Ξ_L(Q, V)| ≤ L³/8`. -/
theorem combR_lowT_uniform_bound (L : ℕ) (x : ℂ × ℂ) (h1 : ‖x.1‖ ≤ lowTA_rho)
    (h2 : ‖x.2‖ ≤ lowTA_rho) :
    ∃ ℓ : ℂ, HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1) ℓ ∧
      Complex.exp ℓ = MvPolynomial.aeval ![x.1, x.2] (lowT_Xi L) ∧
      ‖ℓ‖ ≤ (L : ℝ) ^ 3 / 8 := by
  set θ : ℝ := Real.exp (-4) with hθ_def
  have hθ0 : 0 < θ := Real.exp_pos _
  have hρ : lowTA_rho = θ * Real.exp (-20) := by
    rw [lowTA_rho, hθ_def, ← Real.exp_add]
    norm_num
  have hθ25 : θ ≤ 1 / 25 := by
    have he := Real.exp_one_gt_d9
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h25 : (25 : ℝ) ≤ Real.exp 4 := by
      rw [h4]
      calc (25 : ℝ) ≤ 2.7 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [hθ_def, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h25
  have hθ1 : θ < 1 := by linarith
  have hlt : lowTA_rho < Real.exp (-20) := Real.exp_lt_exp.2 (by norm_num)
  have hx : x ∈ lowTA_polydisc (Real.exp (-20)) := ⟨h1.trans_lt hlt, h2.trans_lt hlt⟩
  obtain ⟨hs, hsum⟩ := combR_lowTU_DSOn_ell L x hx
  simp only [lowTX_coeff_map] at hs hsum
  refine ⟨lowTX_ell L x, hsum, combR_lowTU_exp_ell L x hx, ?_⟩
  set f : (Fin 2 →₀ ℕ) → ℂ := fun e ↦
    ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1 with hf_def
  have hline : HasSum (fun n : ℕ ↦ ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
      f e) (lowTX_ell L x) := by
    rw [← hsum.tsum_eq]
    refine (hs.of_norm.hasSum.tsum_fiberwise Finsupp.degree).congr_fun fun n ↦ ?_
    have hset : Finsupp.degree ⁻¹' {n} =
        (((Finset.univ : Finset (Fin 2)).finsuppAntidiag n : Finset (Fin 2 →₀ ℕ)) :
          Set (Fin 2 →₀ ℕ)) := by
      ext e
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    rw [hset]
    exact (Finset.tsum_subtype' _ f).symm
  have hF0 : ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag 0, f e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Finset.mem_finsuppAntidiag, Fin.sum_univ_two] at he
    have he0 : e = 0 := by
      ext d
      fin_cases d
      · simp only [Fin.zero_eta, Finsupp.coe_zero, Pi.zero_apply]
        omega
      · simp only [Fin.mk_one, Finsupp.coe_zero, Pi.zero_apply]
        omega
    rw [he0, hf_def]
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, lowTX_constantCoeff_logXi]
  have hρx1 : ‖x.1‖ ≤ θ * Real.exp (-20) := hρ ▸ h1
  have hρx2 : ‖x.2‖ ≤ θ * Real.exp (-20) := hρ ▸ h2
  have hshift := (hasSum_nat_add_iff' 1).2 hline
  simp only [Finset.sum_range_one, hF0, sub_zero] at hshift
  have hg : HasSum (fun n : ℕ ↦ 3 * (L : ℝ) ^ 3 * θ * θ ^ n) (3 * (L : ℝ) ^ 3 * θ * (1 - θ)⁻¹) :=
    (hasSum_geometric_of_lt_one hθ0.le hθ1).mul_left _
  have hle := hshift.norm_le_of_bounded hg fun n ↦ by
    rw [mul_assoc, ← pow_succ']
    exact combR_lowTU_norm_degree_part_le L hθ0 x hρx1 hρx2 (n + 1)
  refine hle.trans ?_
  have hinv : (1 - θ)⁻¹ ≤ 25 / 24 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hL : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
  calc 3 * (L : ℝ) ^ 3 * θ * (1 - θ)⁻¹ ≤ 3 * (L : ℝ) ^ 3 * (1 / 25) * (25 / 24) := by
        gcongr
    _ = (L : ℝ) ^ 3 / 8 := by ring

end

end Ising3D
