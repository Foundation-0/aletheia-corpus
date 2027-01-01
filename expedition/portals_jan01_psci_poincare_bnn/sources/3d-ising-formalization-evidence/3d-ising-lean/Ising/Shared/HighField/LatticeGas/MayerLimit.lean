import Ising.Shared.HighField.LatticeGas.LatticeGasIdentity
import Ising.Shared.Lattice.Series.CoeffConvergence
import Ising.Shared.Pressure.Convergence.PressureExists
import Ising.Shared.Foundations.BondsDensity

/-!
# The Mayer coefficients of the ferromagnet: existence, bound, and the pressure in a field
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

/-- For `K ≥ 0` and `0 < x < 1`, the normalised series `N⁻¹ Σ_n c_n xⁿ` of a box tends to
`P(K, h) - 3K - h` with `x = e^{-2h}`. -/
theorem tendsto_tsum_gasLogCoeff_div (K : ℝ) (hK : 0 ≤ K) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun L : Fin 3 → ℕ ↦
        ∑' n : ℕ, gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ) * x ^ n) atTop
      (𝓝 (pressure (fun _ ↦ K) (-(Real.log x) / 2) - 3 * K + Real.log x / 2)) := by
  set hx : ℝ := -(Real.log x) / 2 with hhx
  have hexp : Real.exp (-2 * hx) = x := by
    rw [hhx, show -2 * (-Real.log x / 2) = Real.log x by ring, Real.exp_log hx0]
  have key : ∀ L : Fin 3 → ℕ, 1 ≤ L 0 * L 1 * L 2 →
      ∑' n : ℕ, gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ) * x ^ n =
        Real.log (partitionFn (box L) (fun _ ↦ K) hx) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
          K * (((bonds (box L)).card : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) - hx := by
    intro L hL
    set N : ℝ := ((L 0 * L 1 * L 2 : ℕ) : ℝ) with hN
    have hNpos : 0 < N := by rw [hN]; exact_mod_cast hL
    have hcard : ((box L).card : ℝ) = N := by rw [hN, card_box]
    have hs := (hasSum_gasLogCoeff (box L) K hK x hx0.le hx1).div_const N
    have hs' : HasSum (fun n : ℕ ↦ gasLogCoeff (box L) K n / N * x ^ n)
        (Real.log ((latticeGasPoly (box L) K).eval x) / N) := by
      convert hs using 1
      funext n
      ring
    rw [hs'.tsum_eq]
    have hZ := partitionFn_eq_latticeGasPoly (box L) K hx
    rw [hexp] at hZ
    have hZpos := partitionFn_pos (box L) (fun _ ↦ K) hx
    have hpoly : (latticeGasPoly (box L) K).eval x ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hZ
      exact hZpos.ne' hZ
    rw [hZ, Real.log_mul (Real.exp_pos _).ne' hpoly, Real.log_exp, hcard]
    field_simp
    ring
  have hev : ∀ᶠ L : Fin 3 → ℕ in atTop,
      Real.log (partitionFn (box L) (fun _ ↦ K) hx) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
          K * (((bonds (box L)).card : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) - hx =
        ∑' n : ℕ, gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ) * x ^ n := by
    filter_upwards [eventually_ge_atTop (fun _ ↦ 1)] with L hL
    refine (key L ?_).symm
    have h0 : 1 ≤ L 0 := hL 0
    have h1 : 1 ≤ L 1 := hL 1
    have h2 : 1 ≤ L 2 := hL 2
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine Tendsto.congr' hev ?_
  have hlim := ((tendsto_pressure (fun _ ↦ K) hx).sub
    (tendsto_card_bonds_box_div.const_mul K)).sub_const hx
  convert hlim using 2
  rw [hhx]
  ring

/-- The Mayer coefficients are the coefficientwise box limits of `N⁻¹ c_n`; they vanish at
`n = 0`, obey the Lee–Yang bound, and generate `P(K, h) - 3K - h` at `x = e^{-2h}`. -/
theorem mayerCoeff_spec (K : ℝ) (hK : 0 ≤ K) :
    (∀ n : ℕ, Tendsto (fun L : Fin 3 → ℕ ↦
        gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop (𝓝 (mayerCoeff n K))) ∧
      mayerCoeff 0 K = 0 ∧ (∀ n : ℕ, 1 ≤ n → |mayerCoeff n K| ≤ 1 / n) ∧
      ∀ x : ℝ, 0 < x → x < 1 → HasSum (fun n : ℕ ↦ mayerCoeff n K * x ^ n)
        (pressure (fun _ ↦ K) (-(Real.log x) / 2) - 3 * K + Real.log x / 2) := by
  have hb : ∀ (L : Fin 3 → ℕ) (n : ℕ), 1 ≤ n →
      |gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)| ≤ 1 / n := by
    intro L n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rcases (Nat.cast_nonneg (α := ℝ) (L 0 * L 1 * L 2)).eq_or_lt with hN | hN
    · rw [← hN, div_zero, abs_zero]
      positivity
    · rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
      have := abs_gasLogCoeff_le (box L) K hK n hn
      rw [card_box] at this
      calc |gasLogCoeff (box L) K n| ≤ ((L 0 * L 1 * L 2 : ℕ) : ℝ) / n := this
        _ = 1 / n * ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by ring
  obtain ⟨b, hlim, hb0, hbb, hsum⟩ := exists_tendsto_coeff_of_tendsto_tsum
    (atTop : Filter (Fin 3 → ℕ))
    (fun L n ↦ gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ))
    (fun x ↦ pressure (fun _ ↦ K) (-(Real.log x) / 2) - 3 * K + Real.log x / 2)
    (fun L ↦ by simp [gasLogCoeff_zero]) hb
    (fun x hx0 hx1 ↦ tendsto_tsum_gasLogCoeff_div K hK x hx0 hx1)
  have heq : ∀ n : ℕ, mayerCoeff n K = b n := fun n ↦ (hlim n).limUnder_eq
  refine ⟨fun n ↦ ?_, ?_, fun n hn ↦ ?_, fun x hx0 hx1 ↦ ?_⟩
  · rw [heq n]
    exact hlim n
  · rw [heq 0, hb0]
  · rw [heq n]
    exact hbb n hn
  · simp_rw [heq]
    exact hsum x hx0 hx1

/-- For `K ≥ 0` the Mayer coefficient is a genuine limit over boxes. -/
theorem tendsto_mayerCoeff (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    Tendsto (fun L : Fin 3 → ℕ ↦ gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (mayerCoeff n K)) :=
  (mayerCoeff_spec K hK).1 n

/-- Lee–Yang bound on the Mayer coefficients. -/
theorem abs_mayerCoeff_le_one_div (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    |mayerCoeff n K| ≤ 1 / n :=
  (mayerCoeff_spec K hK).2.2.1 n hn

/-- For `K ≥ 0` and `h > 0` the Mayer series is the pressure in the field `h`. -/
theorem fieldPressureSeries_eq_pressure (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    fieldPressureSeries K h = pressure (fun _ ↦ K) h := by
  obtain ⟨-, h0, -, hsum⟩ := mayerCoeff_spec K hK
  set x : ℝ := Real.exp (-2 * h) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hs := hsum x hx0 hx1
  rw [hx, Real.log_exp, show -(-2 * h) / 2 = h by ring] at hs
  have hs' := (hasSum_nat_add_iff' 1).2 hs
  simp only [Finset.range_one, Finset.sum_singleton, h0, zero_mul, sub_zero] at hs'
  have hterm : ∀ n : ℕ, Real.exp (-2 * h * ((n : ℝ) + 1)) = Real.exp (-2 * h) ^ (n + 1) := by
    intro n
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  unfold fieldPressureSeries
  simp_rw [hterm]
  rw [hs'.tsum_eq]
  ring

end Ising3D
