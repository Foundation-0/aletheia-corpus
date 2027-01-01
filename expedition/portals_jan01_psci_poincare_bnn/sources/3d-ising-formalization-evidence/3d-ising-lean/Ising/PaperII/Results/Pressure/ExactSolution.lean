import Ising.PaperII.Results.Definitions.ExactSolution
import Ising.PaperII.Results.Pressure.Uniqueness
import Ising.PaperII.Results.Pressure.FieldSeriesAndRemainder
import Ising.PaperII.Results.Arithmetic.DivisibilityAndDegree
import Ising.PaperII.Results.CriticalPhenomena.TemperatureAndHeatBounds
import Ising.PaperII.Numerics.TreeBounds.Cauchy

/-!
# Paper II, revision 84385d0: new results, part A

Theorems: uniqueness_transcendental, exact_solution, coefficient_root_average,
critical_root_moments.

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- `deg B_n < 2n + 1` for `n ≥ 1` (from C8). -/
theorem chR84A_aux_natDegree_Bpoly_lt (n : ℕ) (hn : 1 ≤ n) :
    (Bpoly n).natDegree < 2 * n + 1 := by
  obtain ⟨P, -, hB, hdeg⟩ := divisibility_and_degree n hn
  rw [hB]
  exact lt_of_le_of_lt ((natDegree_map_le).trans hdeg) (Nat.lt_succ_self _)

/-- `B_n(y) = Σ_{k ≤ 2n} a_{n,k} y^k` at a real `y`. -/
theorem chR84A_aux_Bval_eq_sum (n : ℕ) (hn : 1 ≤ n) (y : ℝ) :
    Bval n y = ∑ k ∈ Finset.range (2 * n + 1), (((Bpoly n).coeff k : ℚ) : ℝ) * y ^ k := by
  rw [Bval, aeval_eq_sum_range' (chR84A_aux_natDegree_Bpoly_lt n hn)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def, eq_ratCast]

/-- **C81 (Theorem `thm:pressure-uniqueness`, the transcendental clause).** (06:85-86; proof
06:144-147; intro 01:200-201 of 7431775a) "If `y` is transcendental over `ℚ`, the single function
`f_y` suffices" to determine every integer `a_{n,k}`. As in clause 3 of C16 with the infinite set
replaced by the single point `y`, the competing array must now be integral (with real entries the
clause is false: one value cannot fix `2n + 1` real coefficients). -/
theorem uniqueness_transcendental (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1)
    (hy : Transcendental ℚ y) (F : ℂ → ℂ) (hF : IsExactRepresentation y F)
    (T : ℂ⟦X⟧) (hT0 : PowerSeries.constantCoeff T = 0)
    (hT : PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2)
    (a : ℕ → ℕ → ℤ)
    (ha : ∀ n : ℕ, 1 ≤ n →
      ((∑ k ∈ Finset.range (2 * n + 1), (a n k : ℝ) * y ^ k : ℝ) : ℂ) =
        (n : ℂ) * PowerSeries.coeff n (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T)) :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ 2 * n → ((a n k : ℤ) : ℚ) = (Bpoly n).coeff k := by
  intro n hn k hk
  have hU := (pressure_uniqueness.2.1 y hy0 hy1).2 T hT0 hT F hF n hn
  have hR : ∑ k ∈ Finset.range (2 * n + 1), (a n k : ℝ) * y ^ k = Bval n y :=
    Complex.ofReal_injective ((ha n hn).trans hU)
  set Q : ℚ[X] := ∑ i ∈ Finset.range (2 * n + 1),
    C (((a n i : ℤ) : ℚ) - (Bpoly n).coeff i) * X ^ i with hQdef
  have hQ : aeval y Q = 0 := by
    rw [hQdef, map_sum]
    simp only [map_mul, map_pow, aeval_X, aeval_C, eq_ratCast, map_sub, Rat.cast_intCast,
      sub_mul, Finset.sum_sub_distrib]
    rw [hR, chR84A_aux_Bval_eq_sum n hn, sub_self]
  have hQ0 : Q = 0 := by
    by_contra hne
    exact hy ⟨Q, hne, hQ⟩
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff k) hQ0
  simp only [hQdef, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp only [Ne.symm hb, ↓reduceIte])
    (fun h ↦ absurd (Finset.mem_range.2 (by omega)) h)] at hc
  simp only [↓reduceIte] at hc
  exact sub_eq_zero.1 hc

/-- The partial sums of `pressureTerm` are the truncated pressures. -/
theorem chR84A_aux_sum_pressureTerm (N : ℕ) (y h : ℝ) :
    ∑ n ∈ Finset.range (N + 1), pressureTerm n y h = truncatedPressure N y h := by
  induction N with
  | zero => simp [pressureTerm, truncatedPressure, couplingOf]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, truncatedPressure, truncatedPressure,
      Finset.sum_Icc_succ_top (by omega)]
    simp only [pressureTerm, Nat.succ_ne_zero, ↓reduceIte]
    ring

/-- The series of `pressureTerm` converges absolutely to the pressure (from C13). -/
theorem chR84A_aux_hasSum_pressureTerm (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) (h : ℝ) :
    Summable (fun n ↦ |pressureTerm n y h|) ∧
      HasSum (fun n ↦ pressureTerm n y h) (pressure3D y h) := by
  have hS := pressure_in_magnetic_field.2.2.1 y hy h
  have hE := pressure_in_magnetic_field.2.1 y hy h
  have htail : ∀ n : ℕ, pressureTerm (n + 1) y h =
      -(Bval (n + 1) y / ((n : ℝ) + 1) * xiOf y h ^ (n + 1)) := by
    intro n
    simp only [pressureTerm, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_succ]
  have hS' : Summable (fun n ↦ Bval (n + 1) y / ((n : ℝ) + 1) * xiOf y h ^ (n + 1)) :=
    hS.of_abs
  refine ⟨(summable_nat_add_iff 1).1 ?_, ?_⟩
  · simpa only [htail, abs_neg] using hS
  · rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, htail]
    convert hS'.hasSum.neg using 1
    rw [hE]
    simp only [pressureTerm, ↓reduceIte, couplingOf]
    ring

/-- The bound `sech^{2N+2} h/√N` tends to zero. -/
theorem chR84A_aux_bound_tendsto (h : ℝ) :
    Tendsto (fun N : ℕ ↦ (1 / Real.cosh h ^ 2) ^ (N + 1) / Real.sqrt N) atTop (𝓝 0) := by
  have hw0 : 0 ≤ 1 / Real.cosh h ^ 2 := by positivity
  have hw1 : 1 / Real.cosh h ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.one_le_cosh h]
  have hlim : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt N) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) hlim
  exact div_le_div_of_nonneg_right (pow_le_one₀ hw0 hw1) (Real.sqrt_nonneg _)

/-- **C82 (the exact solution; eq:intro-error).** (main.tex:50-54; 01:58-60, 01:99-126 of 7431775a)
The series (eq:intro-pressure) is an exact solution in the sense of `IsExactSolution`, with the
bound `sech^{2N+2} h/√N` of (eq:intro-error); its partial sums are the truncated pressures
`ψ^{[N]}`; and (01:124-126) for every `ε > 0` the first `⌈ε^{-2}⌉` polynomials determine the
pressure (hence the free energy, in units of `k_B T`) within `ε` at every temperature and field,
from above. The last clause is equivalent to `ψ^{[N]} - ψ ≤ 1/√N` for `N ≥ 1` ("the error in the
pressure is at most `1/√N` even at zero field, uniformly in the temperature", 01:125-126); the
`⌈ε^{-2}⌉` wording is that of 84385d0 (01:46-49). -/
theorem exact_solution :
    IsExactSolution pressureTerm (fun N _ h ↦ (1 / Real.cosh h ^ 2) ^ (N + 1) / Real.sqrt N) ∧
    (∀ (N : ℕ) (y h : ℝ),
      ∑ n ∈ Finset.range (N + 1), pressureTerm n y h = truncatedPressure N y h) ∧
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ⌈(ε ^ 2)⁻¹⌉₊ ≤ N → ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      0 ≤ truncatedPressure N y h - pressure3D y h ∧
        truncatedPressure N y h - pressure3D y h ≤ ε := by
  have hErr := pressure_in_magnetic_field.2.2.2.2
  refine ⟨⟨chR84A_aux_hasSum_pressureTerm, fun N hN y hy h ↦ ?_,
    fun _ _ h ↦ chR84A_aux_bound_tendsto h⟩, chR84A_aux_sum_pressureTerm,
    fun ε hε N hN y hy h ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := hErr N hN y hy h
    rw [chR84A_aux_sum_pressureTerm, abs_of_nonneg h0]
    exact h1
  · have hpos : (0 : ℝ) < (ε ^ 2)⁻¹ := by positivity
    have hN1 : 1 ≤ N := le_trans (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne') hN
    have hle : (ε ^ 2)⁻¹ ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
    obtain ⟨h0, h1⟩ := hErr N hN1 y hy h
    refine ⟨h0, h1.trans ?_⟩
    have hw0 : 0 ≤ 1 / Real.cosh h ^ 2 := by positivity
    have hw1 : 1 / Real.cosh h ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [Real.one_le_cosh h]
    have hsq : 1 / ε ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by positivity) (by positivity), div_pow, one_pow, one_div]
      exact hle
    have hs : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) hsq
    calc (1 / Real.cosh h ^ 2) ^ (N + 1) / Real.sqrt N ≤ 1 / Real.sqrt N :=
          div_le_div_of_nonneg_right (pow_le_one₀ hw0 hw1) hs.le
      _ ≤ ε := by
          rw [div_le_iff₀ hs]
          rw [div_le_iff₀ hε] at hsq
          linarith

/-- **C84 (eq:intro-trace of 84385d0).** (eq:intro-trace) `a_{n,k} = (2n+1)⁻¹ Σ_{ω^{2n+1} = 1}
ω^{-k} B_n(ω)` for `0 ≤ k ≤ 2n`, the sum over the powers of a primitive `(2n+1)`-th root of unity.
(C9 is the trace form over `K_q(y)/K_q(y^q)`; this is the pointwise form now displayed in the
introduction.) -/
theorem coefficient_root_average (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n) (ω : ℂ)
    (hω : IsPrimitiveRoot ω (2 * n + 1)) :
    (((Bpoly n).coeff k : ℚ) : ℂ) = ((2 * n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (2 * n + 1), ((ω ^ j)⁻¹) ^ k * aeval (ω ^ j) (Bpoly n) := by
  set M : ℕ := 2 * n + 1 with hMdef
  set P : ℂ[X] := (Bpoly n).map (algebraMap ℚ ℂ) with hPdef
  have hdeg : P.natDegree < M :=
    lt_of_le_of_lt natDegree_map_le (chR84A_aux_natDegree_Bpoly_lt n hn)
  have hF := Ising3D.bnd_aux_cau_fourier P hdeg hω (k := k) (by omega)
  have hterm : ∀ j ∈ Finset.range M, ((ω ^ j)⁻¹) ^ k * aeval (ω ^ j) (Bpoly n) =
      P.eval (ω ^ j) * ω ^ (j * (M - k)) := by
    intro j _
    have h1 : ω ^ (j * (M - k)) * ω ^ (j * k) = 1 := by
      rw [← pow_add, ← mul_add, Nat.sub_add_cancel (by omega), pow_mul', hω.pow_eq_one, one_pow]
    have h2 : ω ^ (j * (M - k)) = ((ω ^ j)⁻¹) ^ k := by
      rw [inv_pow, ← pow_mul]
      exact eq_inv_of_mul_eq_one_left h1
    rw [h2, hPdef, eval_map_algebraMap, mul_comm]
  rw [Finset.sum_congr rfl hterm, hF, hPdef, coeff_map, eq_ratCast]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- **C85 (eq:intro-root of 84385d0).** (eq:intro-root) The roots in `(0, 1)` of the integer
equation (eq:critical-root) used to define `y_N` (`critRoots`) are exactly the roots in `(0, 1)` of
`1 + Σ_{n=1}^N m_n(y) = (N + 1)^{1/4}`, the form the introduction now uses. -/
theorem critical_root_moments (N : ℕ) :
    critRoots N = {y : ℝ | y ∈ Set.Ioo 0 1 ∧ critX N y = ((N : ℝ) + 1) ^ (1 / 4 : ℝ)} := by
  ext y
  simp only [critRoots, Set.mem_ofPred_eq, chCr_aux_aeval_critXPoly]
  refine and_congr_right fun hy ↦ ?_
  have hX : 0 ≤ critX N y := le_trans zero_le_one (chCr_aux_one_le_critX N y hy.1 hy.2.le)
  have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have h4 : ((4 : ℝ) ^ N) ^ 4 = 4 ^ (4 * N) := by rw [← pow_mul, mul_comm]
  have h4pos : (0 : ℝ) < 4 ^ (4 * N) := by positivity
  rw [mul_pow, h4, mul_comm, mul_right_cancel_iff_of_pos h4pos]
  constructor
  · intro h
    rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul hX]
    norm_num
  · intro h
    rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hN]
    norm_num

end IsingGalois
