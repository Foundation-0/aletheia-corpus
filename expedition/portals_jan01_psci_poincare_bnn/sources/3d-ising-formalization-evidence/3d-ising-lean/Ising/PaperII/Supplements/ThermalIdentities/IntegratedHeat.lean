import Ising.Shared.Criticality.BubbleDivergence.Average
import Ising.PaperII.Moments.Heights.Definitions
import Ising.Shared.Criticality.Magnetization.MagContinuity
import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Results.CriticalPhenomena.TemperatureAndHeatBounds
import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Pressure.Truncation.Append
import Ising.PaperII.Pressure.Truncation.Pressure
import Ising.PaperII.Pressure.Analyticity.Thermal

/-!
# Paper II, revision `fc27c1f`: new claims of the appendices (file `P2FCIntHeat`)

Statements designed on 17 December 2026 from the appendices of revision `fc27c1f`; see the
section comment below for the source lines and the proof route.
-/

open Polynomial Filter Topology Asymptotics MeasureTheory
open scoped PowerSeries

set_option autoImplicit false

noncomputable section

namespace Ising3D

/-! ## Statements (appendix B, l.785-795)

Route: unfold `secondDiff`, `heatPN`, `truncatedPressure`, `p2F_PN`, `p2F_psiN`; bridge
`Bpoly`/`exAE_B` (`ch_Bpoly_eq`, `ch_Bval_eq`); `y_N ∈ (0, 1)` and `K_N → K_c > 0` from
`IsingGalois.critical_temperature_bounds`; `y_N^{1-τ} = exp(-4K_N(1-τ))` (`Real.rpow_def_of_pos`);
`S_N = L_N 4^N 𝓕^{[N]}(ξ₀, y)` from `p2M_thermal_polynomial`. Easy-moderate. Algebraicity:
`y_N` is a root of `(4^N X_N)^4 - (N + 1) 4^{4N}`, nonzero at `y = 1` (`chCr_aux_critX_one`);
rational powers of algebraic numbers are algebraic. Moderate. -/

/-- The truncated pressures of the two files agree: `ψ^{[N]}(y, h)` written with `Bval` and with
`exAE_B`. -/
theorem p2FC_aux_ih_trunc_psiN (N : ℕ) (y h : ℝ) :
    IsingGalois.truncatedPressure N y h = p2F_psiN N y h := by
  rw [IsingGalois.truncatedPressure, p2F_psiN, p2M_sum_Icc]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [IsingGalois.ch_Bval_eq (i + 1) (by omega), IsingGalois.xiOf]
  push_cast
  rfl

/-- `p_N(τ) = P_N(4K_N(1 - τ))`: the critical-difference pressure in the variable `x`. -/
theorem p2FC_aux_ih_heatPN (N : ℕ) (hN : 1 ≤ N) (τ : ℝ) :
    IsingGalois.heatPN N τ = p2F_PN N (4 * IsingGalois.critK N * (1 - τ)) := by
  obtain ⟨⟨hy0, -⟩, -⟩ := IsingGalois.chCr_aux_root_facts N hN
  rw [IsingGalois.heatPN, p2F_PN, p2FC_aux_ih_trunc_psiN, Real.rpow_def_of_pos hy0,
    IsingGalois.critK, IsingGalois.couplingOf]
  congr 2
  ring

/-- `ψ^{[N]}(y, 0) = log 2 - (3/4) log y - S_N(y)/(L_N 4^N)`. -/
theorem p2FC_aux_ih_trunc_S (N : ℕ) (y : ℝ) :
    IsingGalois.truncatedPressure N y 0 =
      Real.log 2 - 3 / 4 * Real.log y - aeval y (p2M_S N) / ((p2M_lcm N : ℝ) * 4 ^ N) := by
  rw [IsingGalois.truncatedPressure, p2M_S, map_sum, Finset.sum_div, Real.cosh_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
  have hL : (0 : ℝ) < p2M_lcm N := by exact_mod_cast p2M_lcm_pos N
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  rw [IsingGalois.ch_Bval_eq n h1, IsingGalois.xiOf, Real.cosh_zero, map_mul, map_mul, map_pow,
    map_sub, map_one, aeval_X, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast,
    p2M_weight ℝ N n h1 h2, div_pow]
  field_simp

set_option linter.unusedVariables false in
/-- **(eq:integer-heat)** (B:785-792). For `N ≥ 1` and `0 < d < 1/3`, with `y_N`, `K_N` the root
and coupling of (eq:critical-root), `x = 4K_N(1 - 2d)` and `δ = 4K_N d`:
`H_N(d) = (4K_N)² D_{N,δ}(x) = (2S_N(y_N^{1-2d}) - S_N(y_N^{1-d}) - S_N(y_N^{1-3d}))/(d² L_N 4^N)`,
where `H_N(d) = (p_N(d) - 2p_N(2d) + p_N(3d))/d²` (eq:critical-difference), `D_{N,δ}` is the
centred second difference of `P_N(x) = ψ^{[N]}(e^{-x}, 0)` (eq:thermal-difference) and `S_N` the
thermal polynomial (eq:thermal-polynomial). -/
theorem p2FC_integer_heat (N : ℕ) (hN : 1 ≤ N) (d : ℝ) (hd : 0 < d) (hd3 : d < 1 / 3) :
    IsingGalois.secondDiff (IsingGalois.heatPN N) d =
        (4 * IsingGalois.critK N) ^ 2 *
          p2F_D (p2F_PN N) (4 * IsingGalois.critK N * d)
            (4 * IsingGalois.critK N * (1 - 2 * d)) ∧
      IsingGalois.secondDiff (IsingGalois.heatPN N) d =
        (2 * aeval (IsingGalois.critY N ^ (1 - 2 * d)) (p2M_S N) -
            aeval (IsingGalois.critY N ^ (1 - d)) (p2M_S N) -
            aeval (IsingGalois.critY N ^ (1 - 3 * d)) (p2M_S N)) /
          (d ^ 2 * (p2M_lcm N : ℝ) * 4 ^ N) := by
  obtain ⟨⟨hy0, -⟩, hK, -⟩ := IsingGalois.chCr_aux_root_facts N hN
  have hL : (0 : ℝ) < p2M_lcm N := by exact_mod_cast p2M_lcm_pos N
  constructor
  · rw [IsingGalois.secondDiff, p2F_D]
    simp only [p2FC_aux_ih_heatPN N hN]
    have e1 : 4 * IsingGalois.critK N * (1 - 2 * d) + 4 * IsingGalois.critK N * d =
        4 * IsingGalois.critK N * (1 - d) := by ring
    have e2 : 4 * IsingGalois.critK N * (1 - 2 * d) - 4 * IsingGalois.critK N * d =
        4 * IsingGalois.critK N * (1 - 3 * d) := by ring
    rw [e1, e2]
    field_simp
  · simp only [IsingGalois.secondDiff, IsingGalois.heatPN, p2FC_aux_ih_trunc_S,
      Real.log_rpow hy0]
    field_simp
    ring

/-- **(B:793-795)** "At fixed `d` the step `δ = 4K_N d` tends to `4K_c d > 0`. Thus the factor
`δ^{-2}` stays bounded in the inner limit of (eq:critical-exponent)." -/
theorem p2FC_heat_step (d : ℝ) (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ 4 * IsingGalois.critK N * d) atTop
        (𝓝 (4 * IsingGalois.critCoupling * d)) ∧
      0 < 4 * IsingGalois.critCoupling * d ∧
      ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ((4 * IsingGalois.critK N * d) ^ 2)⁻¹ ≤ C := by
  obtain ⟨-, -, ⟨hc, -⟩, -, -, hK, -⟩ := IsingGalois.critical_temperature_bounds
  refine ⟨(tendsto_const_nhds.mul hK).mul tendsto_const_nhds, by positivity,
    ((2 * IsingGalois.critCoupling * d) ^ 2)⁻¹, ?_⟩
  filter_upwards [hK.eventually (Ioi_mem_nhds (half_lt_self hc))] with N hN
  have hN' : IsingGalois.critCoupling / 2 < IsingGalois.critK N := hN
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
  nlinarith

/-- An integer polynomial at an element integral over `ℚ` is integral over `ℚ`. -/
theorem p2FC_aux_ih_aeval_int (p : ℤ[X]) {x : ℝ} (hx : IsIntegral ℚ x) :
    IsIntegral ℚ (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (isIntegral_algebraMap (R := ℤ) (x := a)).tower_top.mul (hx.pow n)

/-- A rational power `y^q` of a positive `y` integral over `ℚ` is integral over `ℚ`. -/
theorem p2FC_aux_ih_rpow_rat {y : ℝ} (hy : 0 < y) (hyi : IsIntegral ℚ y) (q : ℚ) :
    IsIntegral ℚ (y ^ (q : ℝ)) := by
  have key : (y ^ (q : ℝ)) ^ q.den = y ^ q.num := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_intCast]
    congr 1
    exact_mod_cast Rat.mul_den_eq_num q
  refine IsIntegral.of_pow q.den_pos ?_
  rw [key]
  rcases Int.eq_nat_or_neg q.num with ⟨n, h | h⟩ <;> rw [h]
  · rw [zpow_natCast]
    exact hyi.pow n
  · rw [zpow_neg, zpow_natCast]
    exact (hyi.pow n).inv

/-- `y_N` is algebraic: a root of `(4^N X_N)^4 - (N + 1) 4^{4N}`, a nonzero polynomial since its
value at `y = 1` is `-N 4^{4N}`. -/
theorem p2FC_aux_ih_critY_integral (N : ℕ) (hN : 1 ≤ N) :
    IsIntegral ℚ (IsingGalois.critY N) := by
  obtain ⟨-, -, hroot⟩ := (IsingGalois.critical_temperature_bounds.2.2.2.1 N hN)
  set P : ℚ[X] := IsingGalois.critXPoly N ^ 4 - C (((N : ℚ) + 1) * 4 ^ (4 * N)) with hP
  have hev : ∀ y : ℝ, aeval y P = aeval y (IsingGalois.critXPoly N) ^ 4 -
      ((N : ℝ) + 1) * 4 ^ (4 * N) := fun y ↦ by
    rw [hP, map_sub, map_pow, aeval_C]
    push_cast
    rfl
  refine IsAlgebraic.isIntegral ⟨P, fun h0 ↦ ?_, ?_⟩
  · have h1 := hev 1
    rw [h0, map_zero, IsingGalois.chCr_aux_aeval_critXPoly, IsingGalois.chCr_aux_critX_one,
      mul_one, ← pow_mul, mul_comm N 4] at h1
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h4 : (0 : ℝ) < 4 ^ (4 * N) := by positivity
    nlinarith
  · rw [hev, hroot, sub_self]

/-- **(section 8, l.142-144, made explicit by eq:integer-heat; optional)** "for rational `d` the
difference is an algebraic number determined by `B_1, …, B_N`". -/
theorem p2FC_heat_algebraic (N : ℕ) (hN : 1 ≤ N) (d : ℚ) (hd : 0 < d) (hd3 : d < 1 / 3) :
    IsAlgebraic ℚ (IsingGalois.secondDiff (IsingGalois.heatPN N) (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd3' : (d : ℝ) < 1 / 3 := by
    have h := (Rat.cast_lt (K := ℝ)).2 hd3
    push_cast at h
    exact h
  obtain ⟨⟨hy0, -⟩, -⟩ := IsingGalois.chCr_aux_root_facts N hN
  have hy := p2FC_aux_ih_critY_integral N hN
  have hS : ∀ q : ℚ, IsIntegral ℚ (aeval (IsingGalois.critY N ^ (q : ℝ)) (p2M_S N)) :=
    fun q ↦ p2FC_aux_ih_aeval_int _ (p2FC_aux_ih_rpow_rat hy0 hy q)
  have hden : IsIntegral ℚ ((d : ℝ) ^ 2 * (p2M_lcm N : ℝ) * 4 ^ N) := by
    have : ((d : ℝ) ^ 2 * (p2M_lcm N : ℝ) * 4 ^ N) =
        algebraMap ℚ ℝ (d ^ 2 * (p2M_lcm N : ℚ) * 4 ^ N) := by push_cast; rfl
    rw [this]
    exact isIntegral_algebraMap
  rw [(p2FC_integer_heat N hN d hd' hd3').2, div_eq_mul_inv]
  refine IsIntegral.isAlgebraic (IsIntegral.mul ?_ hden.inv)
  have h1 := hS (1 - 2 * d)
  have h2 := hS (1 - 1 * d)
  have h3 := hS (1 - 3 * d)
  push_cast at h1 h2 h3
  rw [one_mul] at h2
  exact ((isIntegral_algebraMap (R := ℤ) (x := 2)).tower_top.mul h1).sub h2 |>.sub h3

end Ising3D

end
