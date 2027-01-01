import Ising.PaperII.Pressure.Truncation.Bound
import Ising.PaperII.Arithmetic.CyclotomicNorms.Int
import Ising.PaperII.MagneticField.Correlations.Main

/-!
# Stage P2F: the truncation errors `1/√N` and `w^{N+1}/√N`, uniform convergence

Paper II, sections 5.4, 5.5 (`05-zero-field.tex`, lines 333-411) and 6.2
(`06-magnetic-field.tex`, lines 70-108).

Notation: `y = e^{-4K} = exAE_y K` (`0 < y ≤ 1` is `0 ≤ K`), `w = 1 / cosh h ^ 2 = sech² h`,
`ψ^{[N]}(y, h) = exAP_psiSeries N K h`, `ψ_{3D}(y, h) = pressure (fun _ ↦ K) h`,
`ψ_V(y, h) = p2E_psi L K h`, `m_n(y) = exAE_M n K`, `m_{V,n}(y) = p2E_mom L K n`.

The two labelled theorems are also stated literally in the variables `(y, h)`, through

* `p2F_K y = -(1/4) log y`, the coupling at `y`;
* `p2F_psi3D y h = ψ_{3D}(y, h)`, the infinite-volume pressure at the coupling `p2F_K y`;
* `p2F_psiN N y h`, the expression in (eq:field) with the sum truncated at `n = N`
  (`p2F_psiN_eq`: it is `exAP_psiSeries N K h` at `y = e^{-4K}`).

Contents:

* `p2F_finite_pressure_uniform`, `p2F_finite_zero_pressure`: (eq:finite-pressure) converges
  uniformly up to `w = 1`, uniformly in the volume and the temperature, and
  (eq:finite-zero-pressure);
* `p2F_finiteerror`, `p2F_finiteerror_bound`, `p2F_zero_field_interval`,
  `p2F_zero_field_cauchy`: (eq:finiteerror) and its consequences, without hypotheses;
* `p2F_field_error_chain`, `p2F_field_error`: (eq:field-error);
* `p2F_error`: (eq:error);
* `p2F_zero_uniform`, `p2F_field_uniform`: absolute and uniform convergence;
* `p2F_cor_zero`: cor:zero as a whole; `p2F_pressureintro`: thm:pressureintro as a whole.
-/

open Polynomial MeasureTheory Filter Topology

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The variables `(y, h)` -/

/-- The coupling `K = -(1/4) log y` at the temperature variable `y = e^{-4K}`. -/
def p2F_K (y : ℝ) : ℝ := -(1 / 4) * Real.log y

/-- The infinite-volume pressure `ψ_{3D}(y, h)` as a function of `y = e^{-4K}` and of the reduced
field. -/
def p2F_psi3D (y h : ℝ) : ℝ := pressure (fun _ ↦ p2F_K y) h

/-- The truncated pressure `ψ^{[N]}(y, h)` of thm:pressureintro: the expression in (eq:field),
`log(2 cosh h) - (3/4) log y - Σ_{n=1}^N (B_n(y)/n) ((1 - y)/(4 cosh² h))^n`. -/
def p2F_psiN (N : ℕ) (y h : ℝ) : ℝ :=
  Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y - ∑ n ∈ Finset.range N,
    aeval y (exAE_B (n + 1)) / (n + 1) * ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1)

end

/-- `e^{-4K} = y` at `K = -(1/4) log y`, `y > 0`. -/
theorem p2F_y_K (y : ℝ) (hy : 0 < y) : exAE_y (p2F_K y) = y := by
  rw [exAE_y, p2F_K, show -4 * (-(1 / 4) * Real.log y) = Real.log y by ring, Real.exp_log hy]

/-- `-(1/4) log e^{-4K} = K`. -/
theorem p2F_K_y (K : ℝ) : p2F_K (exAE_y K) = K := by
  rw [exAE_y, p2F_K, Real.log_exp]
  ring

/-- `K = -(1/4) log y ≥ 0` for `0 < y ≤ 1`. -/
theorem p2F_K_nonneg (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ p2F_K y := by
  have h := Real.log_nonpos hy.1.le hy.2
  rw [p2F_K]
  linarith

/-- The truncated pressure in the variables `(y, h)` is the library's truncated series at
`y = e^{-4K}`. -/
theorem p2F_psiN_eq (N : ℕ) (K h : ℝ) : p2F_psiN N (exAE_y K) h = exAP_psiSeries N K h := by
  have h1 := p2E_three_K K
  have h2 : (1 - exAE_y K) / (4 * Real.cosh h ^ 2) = exAE_d K / Real.cosh h ^ 2 := by
    rw [exAE_d, div_div]
  rw [p2F_psiN, exAP_psiSeries, h2]
  linarith

/-- The infinite-volume pressure in the variables `(y, h)` at `y = e^{-4K}`. -/
theorem p2F_psi3D_eq (K h : ℝ) : p2F_psi3D (exAE_y K) h = pressure (fun _ ↦ K) h := by
  rw [p2F_psi3D, p2F_K_y]

/-- A property of all `(e^{-4K}, K)` with `K ≥ 0` gives the property at all `0 < y ≤ 1`. -/
theorem p2F_forall_y (P : ℝ → Prop) (h : ∀ K : ℝ, 0 ≤ K → P (exAE_y K)) (y : ℝ)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) : P y := by
  have h1 := h (p2F_K y) (p2F_K_nonneg y hy)
  rwa [p2F_y_K y hy.1] at h1

/-! ### General lemmas -/

/-- A sequence of functions with error at most `1/√N` after `N` terms converges uniformly. -/
theorem p2F_uniform_of_error {α : Type*} (F : ℕ → α → ℝ) (f : α → ℝ) (s : Set α)
    (h : ∀ N : ℕ, 1 ≤ N → ∀ x ∈ s, |F N x - f x| ≤ 1 / Real.sqrt N) :
    TendstoUniformlyOn F f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with N h1 h2 x hx
  rw [dist_comm, Real.dist_eq]
  exact (h N h2 x hx).trans_lt h1

/-- **The weighted tail** (proof of thm:pressureintro, `06`, lines 99-105, for a general sequence).
If `0 ≤ a_n ≤ 1/√(n+1)` and `0 ≤ w ≤ 1`, then for `N ≥ 1` the tail `Σ_{n > N} a_n w^n/n` is
summable and `0 ≤ ½ Σ_{n > N} a_n w^n/n ≤ (w^{N+1}/2) Σ_{n > N} a_n/n`,
`½ Σ_{n > N} a_n/n ≤ ½ Σ_{n > N} n^{-3/2} ≤ 1/√N`. -/
theorem p2F_tail_chain (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n : ℕ, a n ≤ 1 / Real.sqrt (n + 1)) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (N : ℕ)
    (hN : 1 ≤ N) :
    (Summable fun n : ℕ ↦ a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ)) ∧
    (Summable fun n : ℕ ↦ a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) * w ^ (n + N + 1)) ∧
    0 ≤ 1 / 2 * ∑' n : ℕ, a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) * w ^ (n + N + 1) ∧
    1 / 2 * ∑' n : ℕ, a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) * w ^ (n + N + 1) ≤
      w ^ (N + 1) / 2 * ∑' n : ℕ, a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) ∧
    1 / 2 * ∑' n : ℕ, a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) ≤
      1 / 2 * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
    1 / 2 * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / Real.sqrt N ∧
    w ^ (N + 1) / 2 * ∑' n : ℕ, a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) ≤
      w ^ (N + 1) / Real.sqrt N := by
  have hterm : ∀ n : ℕ, a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) ≤
      ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro n
    have hpos : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
    have h1 := ha1 (n + N + 1)
    generalize ((n + N + 1 : ℕ) : ℝ) = x at hpos h1 ⊢
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hpos
    have h2 : 1 / Real.sqrt (x + 1) ≤ 1 / Real.sqrt x :=
      one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt (by linarith))
    rw [exAB_gam_rpow_neg _ hpos, div_le_iff₀ hpos]
    refine (h1.trans h2).trans (le_of_eq ?_)
    field_simp
  have hnn : ∀ n : ℕ, 0 ≤ a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) := fun n ↦
    div_nonneg (ha0 _) (Nat.cast_nonneg _)
  have hs1 : Summable fun n : ℕ ↦ a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) :=
    Summable.of_nonneg_of_le hnn hterm (exAB_summable_tail N)
  have hw : ∀ n : ℕ, a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) * w ^ (n + N + 1) ≤
      w ^ (N + 1) * (a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ)) := by
    intro n
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hw0 hw1 (by omega)) (hnn n)
  have hnn2 : ∀ n : ℕ, 0 ≤ a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) * w ^ (n + N + 1) := fun n ↦
    mul_nonneg (hnn n) (pow_nonneg hw0 _)
  have hs2 : Summable fun n : ℕ ↦ a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) * w ^ (n + N + 1) :=
    Summable.of_nonneg_of_le hnn2 hw (hs1.mul_left _)
  have h3 := hs1.tsum_le_tsum hterm (exAB_summable_tail N)
  have h4 := exAB_tail_le N hN
  have h5 : 2 / Real.sqrt (N : ℝ) = 2 * (1 / Real.sqrt N) := by ring
  have h8 := hs2.tsum_le_tsum hw (hs1.mul_left _)
  rw [tsum_mul_left] at h8
  have h9 : 0 ≤ ∑' n : ℕ, a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) * w ^ (n + N + 1) :=
    tsum_nonneg hnn2
  refine ⟨hs1, hs2, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hwn : 0 ≤ w ^ (N + 1) / 2 := by positivity
  refine (mul_le_mul_of_nonneg_left (h3.trans h4) hwn).trans (le_of_eq (by ring))

/-! ### The finite-volume series up to `w = 1` -/

/-- **"The series in (eq:finite-pressure) therefore converges uniformly up to `w = 1`"** (`05`,
lines 338-340), with the bound "independent of the volume and temperature": the partial sums of
`½ Σ_{n ≥ 1} m_{V,n}(y) w^n/n` converge uniformly on the set of all `(L, K, w)` with `L ≥ 1`,
`K ≥ 0` (`0 < y ≤ 1`) and `0 ≤ w ≤ 1`. (The side of the cube is `L = p.1 + 1`, the coupling
`p.2.1`, and `w = p.2.2`.) -/
theorem p2F_finite_pressure_uniform :
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℕ × ℝ × ℝ) ↦ ∑ n ∈ Finset.range N,
        p2E_mom (p.1 + 1) p.2.1 (n + 1) / (2 * ((n + 1 : ℕ) : ℝ)) * p.2.2 ^ (n + 1))
      (fun p : ℕ × ℝ × ℝ ↦ ∑' n : ℕ,
        p2E_mom (p.1 + 1) p.2.1 (n + 1) / (2 * ((n + 1 : ℕ) : ℝ)) * p.2.2 ^ (n + 1))
      atTop {p | 0 ≤ p.2.1 ∧ p.2.2 ∈ Set.Icc (0 : ℝ) 1} := by
  refine p2F_uniform_of_error _ _ _ fun N hN p hp ↦ ?_
  obtain ⟨hK, hw0, hw1⟩ := hp
  have hb : ∀ n : ℕ, 0 ≤ p2E_mom (p.1 + 1) p.2.1 (n + 1) / (2 * ((n + 1 : ℕ) : ℝ)) *
      p.2.2 ^ (n + 1) ∧ p2E_mom (p.1 + 1) p.2.1 (n + 1) / (2 * ((n + 1 : ℕ) : ℝ)) *
      p.2.2 ^ (n + 1) ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := fun n ↦ by
    obtain ⟨h1, h2, h3⟩ := p2F_pressure_majorant (p.1 + 1) p.2.1 hK p.2.2 hw0 hw1 (n + 1)
      (by omega)
    exact ⟨h1, h2.trans h3⟩
  have hs := Summable.of_nonneg_of_le (fun n ↦ (hb n).1) (fun n ↦ (hb n).2)
    p2F_majorant_summable
  have h1 := hs.sum_add_tsum_nat_add N
  obtain ⟨-, -, h2, h3, -, -, h4⟩ := p2F_tail_chain (p2E_mom (p.1 + 1) p.2.1)
    (fun n ↦ (p2F_lem_uniform _ _ hK n).1) (fun n ↦ (p2F_lem_uniform _ _ hK n).2) p.2.2 hw0 hw1
    N hN
  have h5 : ∑' n : ℕ, p2E_mom (p.1 + 1) p.2.1 (n + N + 1) / (2 * ((n + N + 1 : ℕ) : ℝ)) *
      p.2.2 ^ (n + N + 1) = 1 / 2 * ∑' n : ℕ, p2E_mom (p.1 + 1) p.2.1 (n + N + 1) /
        ((n + N + 1 : ℕ) : ℝ) * p.2.2 ^ (n + N + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [mul_comm (2 : ℝ), ← div_div]
    ring
  have h6 : p.2.2 ^ (N + 1) / Real.sqrt N ≤ 1 / Real.sqrt N :=
    div_le_div_of_nonneg_right (pow_le_one₀ hw0 hw1) (Real.sqrt_nonneg _)
  rw [← h1, sub_add_cancel_left, abs_neg, h5, abs_of_nonneg h2]
  exact (h3.trans h4).trans h6

/-- **(eq:finite-zero-pressure), with the continuity argument of the text** (`05`, lines
340-347): for every periodic cube and `K ≥ 0`, the pressure `ψ_V(y, h)` is continuous in `h`,
`ψ_V(y, h) = log(2 cosh h) - (3/4) log y - ½ Σ_{n ≥ 1} (m_{V,n}(y)/n) w^n` at every real `h`
(`w = sech² h`), and `ψ_V(y, 0) = log 2 - (3/4) log y - ½ Σ_{n ≥ 1} m_{V,n}(y)/n`, both series
being convergent. -/
theorem p2F_finite_zero_pressure (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    Continuous (fun h : ℝ ↦ p2E_psi L K h) ∧
    (∀ h : ℝ, (Summable fun n : ℕ ↦
        p2E_mom L K (n + 1) / (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1)) ∧
      p2E_psi L K h = Real.log (2 * Real.cosh h) - 3 / 4 * Real.log (exAE_y K) -
        1 / 2 * ∑' n : ℕ, p2E_mom L K (n + 1) / (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1)) ∧
    (Summable fun n : ℕ ↦ p2E_mom L K (n + 1) / ((n : ℝ) + 1)) ∧
    p2E_psi L K 0 = Real.log 2 - 3 / 4 * Real.log (exAE_y K) -
      1 / 2 * ∑' n : ℕ, p2E_mom L K (n + 1) / (n + 1) := by
  exact ⟨continuous_iff_continuousAt.2 fun h ↦ (p2E_hasDerivAt_psi L K h).continuousAt,
    fun h ↦ ⟨(p2E_finite_pressure L K hK h).summable, p2E_finite_pressure_tsum L K hK h⟩,
    (p2E_finite_zero_pressure L K hK).summable, p2E_finite_zero_pressure_tsum L K hK⟩

/-! ### The zero-field truncation error at finite volume -/

/-- **(eq:finiteerror), the whole chain, without hypotheses.** For `K ≥ 0` (`0 < y ≤ 1`),
`N ≥ 1` and every periodic cube of side `L ≥ 2N` (the paper: `L > 2N`):
`0 ≤ ψ^{[N]}(y, 0) - ψ_V(y, 0) = ½ Σ_{n > N} m_{V,n}(y)/n ≤ ½ Σ_{n > N} n^{-3/2}
≤ ½ ∫_N^∞ s^{-3/2} ds = 1/√N` (the index `n > N` is written `n + N + 1`; the moment series
converges). -/
theorem p2F_finiteerror (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N)
    (hL : 2 * N ≤ L) :
    0 ≤ exAP_psiSeries N K 0 - p2E_psi L K 0 ∧
    (Summable fun n : ℕ ↦ p2E_mom L K (n + N + 1) / ((n + N + 1 : ℕ) : ℝ)) ∧
    exAP_psiSeries N K 0 - p2E_psi L K 0 =
      1 / 2 * ∑' n : ℕ, p2E_mom L K (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) ∧
    1 / 2 * ∑' n : ℕ, p2E_mom L K (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) ≤
      1 / 2 * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
    1 / 2 * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      1 / 2 * ∫ s in Set.Ioi (N : ℝ), s ^ (-(3 / 2 : ℝ)) ∧
    1 / 2 * ∫ s in Set.Ioi (N : ℝ), s ^ (-(3 / 2 : ℝ)) = 1 / Real.sqrt N := by
  obtain ⟨h1, h2⟩ := p2E_finiteerror L K hK N hL
  obtain ⟨h3, -, -, -, h4, -, -⟩ := p2F_tail_chain (p2E_mom L K)
    (fun n ↦ (p2F_lem_uniform L K hK n).1) (fun n ↦ (p2F_lem_uniform L K hK n).2) 1 zero_le_one
    le_rfl N hN
  obtain ⟨h5, h6⟩ := p2F_tail_integral N hN
  refine ⟨h2, h3, ?_, h4, h5, h6⟩
  rw [h1.tsum_eq]
  ring

/-- **(eq:finiteerror), first and last member**: for `K ≥ 0`, `N ≥ 1` and `L ≥ 2N`,
`0 ≤ ψ^{[N]}(y, 0) - ψ_V(y, 0) ≤ 1/√N`. -/
theorem p2F_finiteerror_bound (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N)
    (hL : 2 * N ≤ L) :
    0 ≤ exAP_psiSeries N K 0 - p2E_psi L K 0 ∧
      exAP_psiSeries N K 0 - p2E_psi L K 0 ≤ 1 / Real.sqrt N := by
  obtain ⟨h1, -, h2, h3, h4, h5⟩ := p2F_finiteerror L K hK N hN hL
  exact ⟨h1, by linarith⟩

/-- **"All periodic cubes of side `L > 2N` have pressures in the same interval of width `1/√N`"**
(`05`, lines 384-385): for `K ≥ 0` and `N ≥ 1`, every cube of side `L ≥ 2N` has
`ψ_V(y, 0) ∈ [ψ^{[N]}(y, 0) - 1/√N, ψ^{[N]}(y, 0)]`; in particular two such pressures differ by
at most `1/√N`. -/
theorem p2F_zero_field_interval (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    (∀ (L : ℕ) [NeZero L], 2 * N ≤ L → p2E_psi L K 0 ∈
      Set.Icc (exAP_psiSeries N K 0 - 1 / Real.sqrt N) (exAP_psiSeries N K 0)) ∧
    ∀ (L L' : ℕ) [NeZero L] [NeZero L'], 2 * N ≤ L → 2 * N ≤ L' →
      |p2E_psi L K 0 - p2E_psi L' K 0| ≤ 1 / Real.sqrt N := by
  have h : ∀ (L : ℕ) [NeZero L], 2 * N ≤ L → p2E_psi L K 0 ∈
      Set.Icc (exAP_psiSeries N K 0 - 1 / Real.sqrt N) (exAP_psiSeries N K 0) := by
    intro L _ hL
    obtain ⟨h1, h2⟩ := p2F_finiteerror_bound L K hK N hN hL
    constructor <;> linarith
  refine ⟨h, fun L L' _ _ hL hL' ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h L hL
  obtain ⟨h3, h4⟩ := h L' hL'
  rw [abs_le]
  constructor <;> linarith

/-- **Existence of the zero-field limit (eq:model-limit), by the paper's argument** (`05`, lines
385-386), without hypotheses: for `K ≥ 0` the sequence `ψ_{L³}(y, 0)` is a Cauchy sequence,
hence convergent (and its limit is `ψ_{3D}(y, 0)`). -/
theorem p2F_zero_field_cauchy (K : ℝ) (hK : 0 ≤ K) :
    CauchySeq (fun L : ℕ ↦ p2E_psi (L + 1) K 0) ∧
      (∃ l : ℝ, Tendsto (fun L : ℕ ↦ p2E_psi (L + 1) K 0) atTop (𝓝 l)) ∧
      Tendsto (fun L : ℕ ↦ p2E_psi (L + 1) K 0) atTop (𝓝 (isoPressure K)) := by
  obtain ⟨h1, h2⟩ := p2E_zero_field_cauchy K hK fun L _ _ n _ ↦ (p2F_lem_uniform L K hK n).2
  exact ⟨h1, h2, p2E_zero_field_limit K⟩

/-! ### The truncation error in the thermodynamic limit -/

/-- **The tail in the proof of thm:pressureintro** (`06`, lines 99-105). For `K ≥ 0`
(`0 < y ≤ 1`), every real `h` with `w = sech² h`, and `N ≥ 1`:
`ψ^{[N]}(y, h) - ψ_{3D}(y, h) = ½ Σ_{n > N} (m_n(y)/n) w^n` and
`0 ≤ ½ Σ_{n > N} (m_n(y)/n) w^n ≤ (w^{N+1}/2) Σ_{n > N} m_n(y)/n ≤ w^{N+1}/√N`, the series being
convergent. -/
theorem p2F_field_error_chain (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (Summable fun n : ℕ ↦ exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ)) ∧
    (Summable fun n : ℕ ↦ exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) *
      (1 / Real.cosh h ^ 2) ^ (n + N + 1)) ∧
    exAP_psiSeries N K h - pressure (fun _ ↦ K) h =
      1 / 2 * ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) *
        (1 / Real.cosh h ^ 2) ^ (n + N + 1) ∧
    0 ≤ 1 / 2 * ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) *
        (1 / Real.cosh h ^ 2) ^ (n + N + 1) ∧
    1 / 2 * ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) *
        (1 / Real.cosh h ^ 2) ^ (n + N + 1) ≤
      (1 / Real.cosh h ^ 2) ^ (N + 1) / 2 *
        ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) ∧
    (1 / Real.cosh h ^ 2) ^ (N + 1) / 2 *
        ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) ≤
      (1 / Real.cosh h ^ 2) ^ (N + 1) / Real.sqrt N := by
  have hw := exAP_sech_sq_mem h
  obtain ⟨h1, h2, h3, h4, -, -, h5⟩ := p2F_tail_chain (fun n ↦ exAE_M n K)
    (fun n ↦ (p2F_lem_uniform_limit K hK n).1) (fun n ↦ (p2F_lem_uniform_limit K hK n).2)
    (1 / Real.cosh h ^ 2) hw.1.le hw.2 N hN
  refine ⟨h1, h2, ?_, h3, h4, h5⟩
  rw [((exAP_main_J56 K hK).2.2.2.2.1 N hN h).1]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [mul_div_right_comm]

/-- **(eq:field-error).** For `K ≥ 0` (`0 < y ≤ 1`), every real `h`, `w = sech² h`, and `N ≥ 1`:
`0 ≤ ψ^{[N]}(y, h) - ψ_{3D}(y, h) ≤ w^{N+1}/√N`. -/
theorem p2F_field_error (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ exAP_psiSeries N K h - pressure (fun _ ↦ K) h ∧
      exAP_psiSeries N K h - pressure (fun _ ↦ K) h ≤
        (1 / Real.cosh h ^ 2) ^ (N + 1) / Real.sqrt N := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := p2F_field_error_chain K hK h N hN
  rw [h1]
  exact ⟨h2, h3.trans h4⟩

/-- **(eq:error).** For `K ≥ 0` (`0 < y ≤ 1`) and `N ≥ 1`:
`0 ≤ ψ^{[N]}(y, 0) - ψ_{3D}(y, 0) ≤ 1/√N`. -/
theorem p2F_error (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ exAP_psiSeries N K 0 - isoPressure K ∧
      exAP_psiSeries N K 0 - isoPressure K ≤ 1 / Real.sqrt N := by
  have h := p2F_field_error K hK 0 N hN
  rw [Real.cosh_zero, one_pow, div_one, one_pow] at h
  exact h

/-- **thm:pressureintro, absolute and uniform convergence** (`06`, line 86). The series
(eq:field) converges absolutely at every `K ≥ 0` (`0 < y ≤ 1`) and every real `h`, and its
partial sums converge uniformly on the domain `{K ≥ 0} × ℝ`; so do the truncated pressures
`ψ^{[N]}` to `ψ_{3D}`. -/
theorem p2F_field_uniform :
    (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, Summable fun n : ℕ ↦
      |aeval (exAE_y K) (exAE_B (n + 1)) / ((n : ℝ) + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)|) ∧
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ) ↦ ∑ n ∈ Finset.range N,
        aeval (exAE_y p.1) (exAE_B (n + 1)) / ((n : ℝ) + 1) *
          (exAE_d p.1 / Real.cosh p.2 ^ 2) ^ (n + 1))
      (fun p : ℝ × ℝ ↦ ∑' n : ℕ, aeval (exAE_y p.1) (exAE_B (n + 1)) / ((n : ℝ) + 1) *
          (exAE_d p.1 / Real.cosh p.2 ^ 2) ^ (n + 1))
      atTop (Set.Ici 0 ×ˢ Set.univ) ∧
    TendstoUniformlyOn (fun (N : ℕ) (p : ℝ × ℝ) ↦ exAP_psiSeries N p.1 p.2)
      (fun p : ℝ × ℝ ↦ pressure (fun _ ↦ p.1) p.2) atTop (Set.Ici 0 ×ˢ Set.univ) := by
  have hdist : ∀ N : ℕ, 1 ≤ N → ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      |exAP_psiSeries N p.1 p.2 - pressure (fun _ ↦ p.1) p.2| ≤ 1 / Real.sqrt N := by
    rintro N hN ⟨K, h⟩ ⟨hK, -⟩
    obtain ⟨h1, h2⟩ := p2F_field_error K hK h N hN
    have hw := exAP_sech_sq_mem h
    rw [abs_of_nonneg h1]
    exact h2.trans (div_le_div_of_nonneg_right (pow_le_one₀ hw.1.le hw.2) (Real.sqrt_nonneg _))
  refine ⟨fun K hK h ↦ ((exAP_main_J56 K hK).2.2.2.1 h).summable.abs, ?_,
    p2F_uniform_of_error _ _ _ hdist⟩
  refine p2F_uniform_of_error _ _ _ fun N hN p hp ↦ ?_
  rw [((exAP_main_J56 p.1 hp.1).2.2.2.1 p.2).tsum_eq, abs_sub_comm]
  refine le_of_eq_of_le (congrArg abs ?_) (hdist N hN p hp)
  rw [exAP_psiSeries]
  ring

/-- **cor:zero, absolute and uniform convergence** (`05`, lines 397-398). The zero-field series
`Σ_{n ≥ 1} (ξ₀^n/n) B_n(y)` converges absolutely for every `K ≥ 0` (`0 < y ≤ 1`), its partial
sums converge uniformly on `K ≥ 0`, and the truncated pressures `ψ^{[N]}(y, 0)` converge to
`ψ_{3D}(y, 0)` uniformly on `K ≥ 0`. -/
theorem p2F_zero_uniform :
    (∀ K : ℝ, 0 ≤ K → Summable fun n : ℕ ↦
      |exAE_d K ^ (n + 1) / ((n : ℝ) + 1) * aeval (exAE_y K) (exAE_B (n + 1))|) ∧
    TendstoUniformlyOn
      (fun (N : ℕ) (K : ℝ) ↦ ∑ n ∈ Finset.range N,
        exAE_d K ^ (n + 1) / ((n : ℝ) + 1) * aeval (exAE_y K) (exAE_B (n + 1)))
      (fun K : ℝ ↦ ∑' n : ℕ,
        exAE_d K ^ (n + 1) / ((n : ℝ) + 1) * aeval (exAE_y K) (exAE_B (n + 1)))
      atTop (Set.Ici 0) ∧
    TendstoUniformlyOn (fun (N : ℕ) (K : ℝ) ↦ exAP_psiSeries N K 0) isoPressure atTop
      (Set.Ici 0) := by
  have hterm : ∀ (K : ℝ) (n : ℕ), exAE_d K ^ (n + 1) / ((n : ℝ) + 1) *
      aeval (exAE_y K) (exAE_B (n + 1)) = aeval (exAE_y K) (exAE_B (n + 1)) / ((n : ℝ) + 1) *
        (exAE_d K / Real.cosh 0 ^ 2) ^ (n + 1) := by
    intro K n
    rw [Real.cosh_zero, one_pow, div_one]
    ring
  obtain ⟨h1, h2, h3⟩ := p2F_field_uniform
  have hg : Set.MapsTo (fun K : ℝ ↦ (K, (0 : ℝ))) (Set.Ici 0)
      (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := fun K hK ↦ ⟨hK, Set.mem_univ _⟩
  simp only [hterm]
  exact ⟨fun K hK ↦ h1 K hK 0, (h2.comp fun K : ℝ ↦ (K, (0 : ℝ))).mono hg,
    (h3.comp fun K : ℝ ↦ (K, (0 : ℝ))).mono hg⟩

/-! ### The two labelled theorems -/

/-- (eq:field) as a convergent series in the variables `(y, h)`, `0 < y ≤ 1`, `h` real. -/
theorem p2F_field_hasSum_y (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) (h : ℝ) :
    HasSum (fun n : ℕ ↦ aeval y (exAE_B (n + 1)) / ((n : ℝ) + 1) *
        ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1))
      (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y - p2F_psi3D y h) := by
  refine p2F_forall_y (fun y ↦ HasSum (fun n : ℕ ↦ aeval y (exAE_B (n + 1)) / ((n : ℝ) + 1) *
        ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1))
      (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y - p2F_psi3D y h)) (fun K hK ↦ ?_) y hy
  have h1 := (exAP_main_J56 K hK).2.2.2.1 h
  have h2 := p2E_three_K K
  have h3 : (1 - exAE_y K) / (4 * Real.cosh h ^ 2) = exAE_d K / Real.cosh h ^ 2 := by
    rw [exAE_d, div_div]
  have h4 : Real.log (2 * Real.cosh h) - 3 / 4 * Real.log (exAE_y K) - pressure (fun _ ↦ K) h =
      3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h := by linarith
  rw [p2F_psi3D_eq, h3, h4]
  exact h1

/-- (eq:field-error) in the variables `(y, h)`, `0 < y ≤ 1`, `h` real, `N ≥ 1`. -/
theorem p2F_field_error_y (N : ℕ) (hN : 1 ≤ N) (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) (h : ℝ) :
    0 ≤ p2F_psiN N y h - p2F_psi3D y h ∧
      p2F_psiN N y h - p2F_psi3D y h ≤ (1 / Real.cosh h ^ 2) ^ (N + 1) / Real.sqrt N := by
  refine p2F_forall_y (fun y ↦ 0 ≤ p2F_psiN N y h - p2F_psi3D y h ∧
      p2F_psiN N y h - p2F_psi3D y h ≤ (1 / Real.cosh h ^ 2) ^ (N + 1) / Real.sqrt N)
    (fun K hK ↦ ?_) y hy
  rw [p2F_psiN_eq, p2F_psi3D_eq]
  exact p2F_field_error K hK h N hN

/-- The term of order `n + 1` of (eq:zero) is the term of (eq:field) at `h = 0`. -/
theorem p2F_zero_term (y : ℝ) (n : ℕ) :
    (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) * aeval y (exAE_B (n + 1)) =
      aeval y (exAE_B (n + 1)) / ((n : ℝ) + 1) *
        ((1 - y) / (4 * Real.cosh 0 ^ 2)) ^ (n + 1) := by
  rw [Real.cosh_zero, one_pow, mul_one, div_pow]
  field_simp

/-- **thm:pressureintro (pressure in a real magnetic field), as a whole.** For `0 < y ≤ 1` and
real `h`, with `w = sech² h`:
(1) `ψ_{3D}(y, h)` is the thermodynamic limit of the pressures of the periodic cubes at
`K = -(1/4) log y`;
(2) (eq:field) `ψ_{3D}(y, h) = log(2 cosh h) - (3/4) log y - Σ_{n ≥ 1} (B_n(y)/n)
((1 - y)/(4 cosh² h))^n`;
(3) the series converges absolutely;
(4) it converges uniformly on the domain `(0, 1] × ℝ`, and so do the truncated pressures;
(5) (eq:field-error) `0 ≤ ψ^{[N]}(y, h) - ψ_{3D}(y, h) ≤ w^{N+1}/√N` for `N ≥ 1`. -/
theorem p2F_pressureintro :
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      Tendsto (fun L : ℕ ↦ p2E_psi (L + 1) (p2F_K y) h) atTop (𝓝 (p2F_psi3D y h))) ∧
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      p2F_psi3D y h = Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y -
        ∑' n : ℕ, aeval y (exAE_B (n + 1)) / ((n : ℝ) + 1) *
          ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1)) ∧
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ, Summable fun n : ℕ ↦
      |aeval y (exAE_B (n + 1)) / ((n : ℝ) + 1) *
        ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1)|) ∧
    (TendstoUniformlyOn
        (fun (N : ℕ) (p : ℝ × ℝ) ↦ ∑ n ∈ Finset.range N,
          aeval p.1 (exAE_B (n + 1)) / ((n : ℝ) + 1) *
            ((1 - p.1) / (4 * Real.cosh p.2 ^ 2)) ^ (n + 1))
        (fun p : ℝ × ℝ ↦ ∑' n : ℕ, aeval p.1 (exAE_B (n + 1)) / ((n : ℝ) + 1) *
            ((1 - p.1) / (4 * Real.cosh p.2 ^ 2)) ^ (n + 1))
        atTop (Set.Ioc 0 1 ×ˢ Set.univ) ∧
      TendstoUniformlyOn (fun (N : ℕ) (p : ℝ × ℝ) ↦ p2F_psiN N p.1 p.2)
        (fun p : ℝ × ℝ ↦ p2F_psi3D p.1 p.2) atTop (Set.Ioc 0 1 ×ˢ Set.univ)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      0 ≤ p2F_psiN N y h - p2F_psi3D y h ∧
        p2F_psiN N y h - p2F_psi3D y h ≤ (1 / Real.cosh h ^ 2) ^ (N + 1) / Real.sqrt N) := by
  have hdist : ∀ N : ℕ, 1 ≤ N → ∀ p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ),
      |p2F_psiN N p.1 p.2 - p2F_psi3D p.1 p.2| ≤ 1 / Real.sqrt N := by
    rintro N hN ⟨y, h⟩ ⟨hy, -⟩
    obtain ⟨h1, h2⟩ := p2F_field_error_y N hN y hy h
    have hw := exAP_sech_sq_mem h
    rw [abs_of_nonneg h1]
    exact h2.trans (div_le_div_of_nonneg_right (pow_le_one₀ hw.1.le hw.2) (Real.sqrt_nonneg _))
  refine ⟨fun y _ h ↦ exAH_torus_field_pressure (p2F_K y) h, fun y hy h ↦ ?_,
    fun y hy h ↦ (p2F_field_hasSum_y y hy h).summable.abs,
    ⟨?_, p2F_uniform_of_error _ _ _ hdist⟩, fun N hN y hy h ↦ p2F_field_error_y N hN y hy h⟩
  · rw [(p2F_field_hasSum_y y hy h).tsum_eq]
    ring
  · refine p2F_uniform_of_error _ _ _ fun N hN p hp ↦ ?_
    rw [(p2F_field_hasSum_y p.1 hp.1 p.2).tsum_eq, abs_sub_comm]
    refine le_of_eq_of_le (congrArg abs ?_) (hdist N hN p hp)
    rw [p2F_psiN]
    ring

/-- **cor:zero (zero-field pressure), as a whole.** For `0 < y ≤ 1`:
(1) `ψ_{3D}(y, 0)` is the thermodynamic limit of the zero-field pressures of the periodic cubes
at `K = -(1/4) log y`;
(2) (eq:zero) `ψ_{3D}(y, 0) = log 2 - (3/4) log y - Σ_{n ≥ 1} ((1 - y)^n/(n 4^n)) B_n(y)`;
(3) the polynomials `B_n` are determined by (eq:thermal-numerator) and (eq:degree): `C_n` is
given by the cyclic norms of `Q_V` on any periodic cube of side `L > 2n`,
`C_n = (1 - y)^n B_n`, `deg B_n ≤ 2n`, and `B_n` is the only polynomial with this property;
(4) the series converges absolutely, and uniformly for `0 < y ≤ 1`, and so do the truncated
pressures;
(5) (eq:error) `0 ≤ ψ^{[N]}(y, 0) - ψ_{3D}(y, 0) ≤ 1/√N` for `N ≥ 1`. -/
theorem p2F_cor_zero :
    (∀ y ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun L : ℕ ↦ p2E_psi (L + 1) (p2F_K y) 0) atTop (𝓝 (p2F_psi3D y 0))) ∧
    (∀ y ∈ Set.Ioc (0 : ℝ) 1,
      p2F_psi3D y 0 = Real.log 2 - 3 / 4 * Real.log y -
        ∑' n : ℕ, (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) *
          aeval y (exAE_B (n + 1))) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ (L : ℕ) [NeZero L], 2 * n < L →
        p2B_iota (exAE_C n) = ((Nat.choose (2 * n) n : ℕ) : RatFunc ℚ) / 2 -
          ((L : RatFunc ℚ) ^ 3)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
            ((Nat.choose (2 * n) (n + m) : ℕ) : RatFunc ℚ) *
              (p2B_cycPoly (RatFunc ℚ) (p2B_QV L) m).coeff m) ∧
      exAE_C n = (1 - X) ^ n * exAE_B n ∧ (exAE_B n).natDegree ≤ 2 * n ∧
      ∀ P : ℤ[X], exAE_C n = (1 - X) ^ n * P → P = exAE_B n) ∧
    ((∀ y ∈ Set.Ioc (0 : ℝ) 1, Summable fun n : ℕ ↦
        |(1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) * aeval y (exAE_B (n + 1))|) ∧
      TendstoUniformlyOn
        (fun (N : ℕ) (y : ℝ) ↦ ∑ n ∈ Finset.range N,
          (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) * aeval y (exAE_B (n + 1)))
        (fun y : ℝ ↦ ∑' n : ℕ,
          (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) * aeval y (exAE_B (n + 1)))
        atTop (Set.Ioc 0 1) ∧
      TendstoUniformlyOn (fun (N : ℕ) (y : ℝ) ↦ p2F_psiN N y 0) (fun y : ℝ ↦ p2F_psi3D y 0)
        atTop (Set.Ioc 0 1)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ p2F_psiN N y 0 - p2F_psi3D y 0 ∧
        p2F_psiN N y 0 - p2F_psi3D y 0 ≤ 1 / Real.sqrt N) := by
  obtain ⟨h1, h2, h3, ⟨h4, h5⟩, h6⟩ := p2F_pressureintro
  have hg : Set.MapsTo (fun y : ℝ ↦ (y, (0 : ℝ))) (Set.Ioc 0 1)
      (Set.Ioc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) := fun y hy ↦ ⟨hy, Set.mem_univ _⟩
  refine ⟨fun y hy ↦ h1 y hy 0, fun y hy ↦ ?_, fun n hn ↦ ⟨fun L _ hL ↦
    p2B_thermal_numerator L n hn hL, (exAE_height_divisibility n hn).1,
    (exAE_height_divisibility n hn).2, exAE_B_unique n hn⟩, ⟨fun y hy ↦ ?_, ?_,
    (h5.comp fun y : ℝ ↦ (y, (0 : ℝ))).mono hg⟩, fun N hN y hy ↦ ?_⟩
  · have h := h2 y hy 0
    simp only [p2F_zero_term]
    rw [h, Real.cosh_zero, mul_one]
  · simp only [p2F_zero_term]
    exact h3 y hy 0
  · simp only [p2F_zero_term]
    exact (h4.comp fun y : ℝ ↦ (y, (0 : ℝ))).mono hg
  · have h := h6 N hN y hy 0
    rwa [Real.cosh_zero, one_pow, div_one, one_pow] at h

end Ising3D
