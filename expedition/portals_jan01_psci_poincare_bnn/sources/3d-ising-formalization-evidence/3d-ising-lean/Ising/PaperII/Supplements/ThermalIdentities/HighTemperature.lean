import Ising.Shared.Criticality.BubbleDivergence.Average
import Ising.Shared.Consequences.Correlations.Ott
import Ising.PaperII.Moments.Heights.Definitions
import Ising.Shared.Criticality.Magnetization.MagContinuity
import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Pressure.Truncation.Pressure
import Ising.PaperII.Pressure.TreeExpansion.Height
import Ising.PaperII.Pressure.Analyticity.HighTemperature
import Ising.PaperII.Pressure.Analyticity.Row
import Ising.PaperII.Arithmetic.LowOrders.HighTemperature
import Ising.PaperII.Supplements.Connections.HighTemperature
import Ising.Shared.Foundations.GibbsModel

/-!
# Paper II, revision `fc27c1f`: new claims of the appendices (file `P2FCHighT`)

Statements designed on 17 December 2026 from the appendices of revision `fc27c1f`; see the
section comment below for the source lines and the proof route.
-/

open Polynomial Filter Topology Asymptotics MeasureTheory
open scoped PowerSeries

set_option autoImplicit false

noncomputable section

namespace Ising3D

/-! ## Statements (appendix C, l.9-22, 40-41, 53-54)

Routes: `p2FC_row_order` from `p2M_thermal_row` and continuity (easy); `p2FC_ht_truncation`
from `p2Z_ht_cumulants`, `p2F_cor_zero` (2), `p2K_B_norm_disk` (`|B_n(y)| ≤ 227^n` for
`|y| ≤ 3/2`), geometric tails as in `p2V_power_tail`, and `ξ₀ ≤ tanh K` (moderate);
`p2FC_sech_expansion` by Taylor bounds for `cosh` (moderate, fiddly); `p2FC_ht_Y` from
`p2V_ht_chi` and `IsBigO` algebra (easy-moderate). -/

/-! ### Helpers -/

/-- `tanh K ≥ 0` for `K ≥ 0`. -/
private theorem p2FC_aux_ht_tanh_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ Real.tanh K := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hK) (Real.cosh_pos K).le

/-- `tanh K → 0` as `K ↓ 0`. -/
private theorem p2FC_aux_ht_tanh_tendsto : Tendsto Real.tanh (𝓝[≥] 0) (𝓝 0) := by
  have h1 : Continuous Real.tanh := by
    have h : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [h]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
  simpa using h2

/-- `ξ₀ = tanh K/(1 + tanh K)²` for every real `K`. -/
private theorem p2FC_aux_ht_d_eq (K : ℝ) :
    exAE_d K = Real.tanh K / (1 + Real.tanh K) ^ 2 := by
  have h1 := (p2M_thermal_row K 1 le_rfl).1
  have h2 : 1 + Real.tanh K ≠ 0 := by linarith [Real.neg_one_lt_tanh K]
  rw [exAE_d, h1]
  field_simp
  ring

/-- For `K ≥ 0`: `0 ≤ ξ₀ ≤ tanh K` and `|ξ₀^n B_n(y)| ≤ (227 tanh K)^n`. -/
private theorem p2FC_aux_ht_term (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ exAE_d K ∧ exAE_d K ≤ Real.tanh K ∧
      |exAE_d K ^ n * aeval (exAE_y K) (exAE_B n)| ≤ (227 * Real.tanh K) ^ n := by
  have ht := p2FC_aux_ht_tanh_nonneg hK
  have hd0 : 0 ≤ exAE_d K := by
    rw [p2FC_aux_ht_d_eq]
    positivity
  have hd1 : exAE_d K ≤ Real.tanh K := by
    rw [p2FC_aux_ht_d_eq, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg ht (by positivity : (0 : ℝ) ≤ 2 * Real.tanh K + Real.tanh K ^ 2)]
  refine ⟨hd0, hd1, ?_⟩
  have hy0 : 0 < exAE_y K := Real.exp_pos _
  have hy1 : exAE_y K ≤ 1 := by
    rw [exAE_y, Real.exp_le_one_iff]
    linarith
  have h1 := p2K_B_norm_disk n (exAE_y K : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]
    linarith)
  have h2 : aeval (exAE_y K : ℂ) (exAE_B n) = ((aeval (exAE_y K) (exAE_B n) : ℝ) : ℂ) :=
    Polynomial.aeval_algebraMap_apply ℂ (exAE_y K) (exAE_B n)
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
  rw [abs_mul, abs_pow, abs_of_nonneg hd0, mul_pow, mul_comm (227 ^ n : ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ hd0 hd1 n) h1 (abs_nonneg _) (by positivity)

/-- If `|a_n| ≤ Q^{n+1}` with `0 ≤ Q ≤ 1/2`, then `|Σ a - Σ_{n<r} a_n| ≤ 2 Q^{r+1}`. -/
private theorem p2FC_aux_ht_tail (a : ℕ → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 2)
    (ha : ∀ n, |a n| ≤ Q ^ (n + 1)) (r : ℕ) :
    |∑' n, a n - ∑ n ∈ Finset.range r, a n| ≤ 2 * Q ^ (r + 1) := by
  have hgeo : HasSum (fun n : ℕ ↦ Q ^ (r + 1) * Q ^ n) (Q ^ (r + 1) * (1 - Q)⁻¹) :=
    (hasSum_geometric_of_lt_one hQ0 (by linarith)).mul_left _
  have hb : ∀ n, ‖a (n + r)‖ ≤ Q ^ (r + 1) * Q ^ n := fun n ↦ by
    rw [Real.norm_eq_abs]
    exact (ha (n + r)).trans (le_of_eq (by ring))
  have hs : Summable a :=
    (summable_nat_add_iff r).1 (Summable.of_norm_bounded hgeo.summable hb)
  rw [← hs.sum_add_tsum_nat_add r, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hgeo hb).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- A sum over `1 ≤ n ≤ r` is a sum over `n < r` of the shifted terms. -/
private theorem p2FC_aux_ht_Icc (f : ℕ → ℝ) (r : ℕ) :
    ∑ n ∈ Finset.Icc 1 r, f n = ∑ n ∈ Finset.range r, f (n + 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- A function that is, for small `K ≥ 0`, `c` times the tail of a series with terms bounded by
`(908 tanh K)^{n+1}` is `O(tanh^{r+1} K)` as `K ↓ 0`. -/
private theorem p2FC_aux_ht_bigO (f : ℝ → ℝ) (r : ℕ) (c : ℝ)
    (hf : ∀ K : ℝ, 0 ≤ K → 908 * Real.tanh K ≤ 1 / 2 →
      ∃ a : ℕ → ℝ, (∀ n, |a n| ≤ (908 * Real.tanh K) ^ (n + 1)) ∧
        f K = c * (∑' n, a n - ∑ n ∈ Finset.range r, a n)) :
    f =O[𝓝[≥] 0] fun K : ℝ ↦ Real.tanh K ^ (r + 1) := by
  refine IsBigO.of_bound (|c| * 2 * 908 ^ (r + 1)) ?_
  have h1 : ∀ᶠ K : ℝ in 𝓝[≥] 0, Real.tanh K < 1 / 1816 :=
    p2FC_aux_ht_tanh_tendsto.eventually_lt_const (by norm_num)
  filter_upwards [h1, self_mem_nhdsWithin] with K hK hK0
  have hK0' : 0 ≤ K := hK0
  have ht := p2FC_aux_ht_tanh_nonneg hK0'
  obtain ⟨a, ha, hfa⟩ := hf K hK0' (by linarith)
  have h2 := p2FC_aux_ht_tail a _ (by positivity) (by linarith) ha r
  rw [hfa, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht]
  calc |c| * |∑' n, a n - ∑ n ∈ Finset.range r, a n|
      ≤ |c| * (2 * (908 * Real.tanh K) ^ (r + 1)) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |c| * 2 * 908 ^ (r + 1) * Real.tanh K ^ (r + 1) := by ring

/-- `3n + 4 ≤ 4^{n+1}`. -/
private theorem p2FC_aux_ht_lin_le (n : ℕ) : 3 * ((n : ℝ) + 1) + 1 ≤ 4 ^ (n + 1) := by
  have h1 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [pow_succ]
  linarith

/-- A bounded factor does not change a big-O bound. -/
private theorem p2FC_aux_ht_bdd_mul {α : Type*} {l : Filter α} {f g u : α → ℝ}
    (hf : f =O[l] fun _ ↦ (1 : ℝ)) (hg : g =O[l] u) : (fun x ↦ f x * g x) =O[l] u := by
  simpa using hf.mul hg

/-- `cosh h = 1 + h²/2 + h⁴/24 + O(h⁶)`. -/
private theorem p2FC_aux_ht_cosh :
    (fun h : ℝ ↦ Real.cosh h - (1 + h ^ 2 / 2 + h ^ 4 / 24)) =O[𝓝 0] fun h : ℝ ↦ h ^ 6 := by
  refine IsBigO.of_bound 1 ?_
  have hev : ∀ᶠ h : ℝ in 𝓝 0, |h| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with h hh
    simpa [Real.dist_eq] using hh
  filter_upwards [hev] with h hh
  have h1 := Real.exp_bound hh (n := 6) (by norm_num)
  have h2 := Real.exp_bound (x := -h) (by rwa [abs_neg]) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg] at h1 h2
  norm_num at h1 h2
  rw [Real.cosh_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  rw [abs_le] at h1 h2 ⊢
  have h6 : 0 ≤ |h| ^ 6 := by positivity
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- `sech² h = 1 - h² + 2h⁴/3 + O(h⁶)`. -/
private theorem p2FC_aux_ht_sech_sq :
    (fun h : ℝ ↦ (Real.cosh h ^ 2)⁻¹ - (1 - h ^ 2 + 2 * h ^ 4 / 3)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 6 := by
  have hinv : (fun h : ℝ ↦ (Real.cosh h ^ 2)⁻¹) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    ((Real.continuous_cosh.pow 2).continuousAt.inv₀ (by simp)).isBigO_one ℝ
  have hT : (fun h : ℝ ↦ -(3 / 8 + 105 / 576 * h ^ 2 + 15 / 576 * h ^ 4 + 1 / 864 * h ^ 6) *
      h ^ 6) =O[𝓝 0] fun h : ℝ ↦ h ^ 6 :=
    p2FC_aux_ht_bdd_mul ((by fun_prop : Continuous fun h : ℝ ↦
      -(3 / 8 + 105 / 576 * h ^ 2 + 15 / 576 * h ^ 4 + 1 / 864 * h ^ 6)).continuousAt.isBigO_one
      ℝ) (isBigO_refl _ _)
  have hE : (fun h : ℝ ↦ ((Real.cosh h + (1 + h ^ 2 / 2 + h ^ 4 / 24)) *
      (1 - h ^ 2 + 2 * h ^ 4 / 3)) * (Real.cosh h - (1 + h ^ 2 / 2 + h ^ 4 / 24))) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 6 :=
    p2FC_aux_ht_bdd_mul ((by fun_prop : Continuous fun h : ℝ ↦
      (Real.cosh h + (1 + h ^ 2 / 2 + h ^ 4 / 24)) *
        (1 - h ^ 2 + 2 * h ^ 4 / 3)).continuousAt.isBigO_one ℝ) p2FC_aux_ht_cosh
  refine (p2FC_aux_ht_bdd_mul hinv (hT.sub hE)).congr_left fun h ↦ ?_
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  field_simp
  ring

/-- The algebra behind `Y = -χ₄/(2χ₂²) = 1 + 12v + 78v² + O(v³)`. -/
private theorem p2FC_aux_ht_Y_alg {l : Filter ℝ} (t a b : ℝ → ℝ) (ht : Tendsto t l (𝓝 0))
    (ha : (fun K ↦ a K - (1 + 6 * t K + 30 * t K ^ 2)) =O[l] fun K ↦ t K ^ 3)
    (hb : (fun K ↦ b K - (-2 - 48 * t K - 636 * t K ^ 2)) =O[l] fun K ↦ t K ^ 3) :
    (fun K ↦ -b K / (2 * a K ^ 2) - (1 + 12 * t K + 78 * t K ^ 2)) =O[l]
      fun K ↦ t K ^ 3 := by
  have hcomp : ∀ g : ℝ → ℝ, Continuous g → Tendsto (fun K ↦ g (t K)) l (𝓝 (g 0)) :=
    fun g hg ↦ (hg.tendsto 0).comp ht
  have ht3 : Tendsto (fun K ↦ t K ^ 3) l (𝓝 0) := by
    convert hcomp (fun x ↦ x ^ 3) (by fun_prop) using 2
    norm_num
  have hP2 : Tendsto (fun K ↦ 1 + 6 * t K + 30 * t K ^ 2) l (𝓝 1) := by
    convert hcomp (fun x ↦ 1 + 6 * x + 30 * x ^ 2) (by fun_prop) using 2
    norm_num
  have hQ : Tendsto (fun K ↦ 1 + 12 * t K + 78 * t K ^ 2) l (𝓝 1) := by
    convert hcomp (fun x ↦ 1 + 12 * x + 78 * x ^ 2) (by fun_prop) using 2
    norm_num
  have hat : Tendsto a l (𝓝 1) := by
    have h := (ha.trans_tendsto ht3).add hP2
    simpa using h
  have hinv : (fun K ↦ (2 * a K ^ 2)⁻¹) =O[l] fun _ ↦ (1 : ℝ) :=
    (((hat.pow 2).const_mul 2).inv₀ (by norm_num)).isBigO_one ℝ
  have hW : (fun K ↦ -(4896 + 25416 * t K + 77760 * t K ^ 2 + 140400 * t K ^ 3) *
      t K ^ 3) =O[l] fun K ↦ t K ^ 3 :=
    p2FC_aux_ht_bdd_mul ((hcomp (fun x ↦ -(4896 + 25416 * x + 77760 * x ^ 2 + 140400 * x ^ 3))
      (by fun_prop)).isBigO_one ℝ) (isBigO_refl _ _)
  have hM : (fun K ↦ 2 * (a K + (1 + 6 * t K + 30 * t K ^ 2)) *
      (1 + 12 * t K + 78 * t K ^ 2)) =O[l] fun _ ↦ (1 : ℝ) :=
    (((hat.add hP2).const_mul 2).mul hQ).isBigO_one ℝ
  have h := p2FC_aux_ht_bdd_mul hinv (hW.sub (hb.add (p2FC_aux_ht_bdd_mul hM ha)))
  refine h.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hat.eventually_ne one_ne_zero] with K hK
  field_simp
  ring

set_option linter.unusedVariables false in
/-- **(C:16-22) The rows in `v = tanh K`.** `ξ₀ = (1 - y)/4 = v/(1 + v)²` for every real `K`; the
row `U_n(v) = ξ₀^n B_n(y)`, as a function of `v` through `y = (1 - v)²/(1 + v)²`,
`ξ₀ = v/(1 + v)²`, is `O(v^n)` at `v = 0`; and as a formal power series in `v` (the challenge's
`xi0V`, `yV`) its coefficients of `v^k`, `k < n`, vanish. -/
theorem p2FC_row_order (n : ℕ) (hn : 1 ≤ n) :
    (∀ K : ℝ, exAE_d K = Real.tanh K / (1 + Real.tanh K) ^ 2) ∧
    (fun v : ℝ ↦ (v / (1 + v) ^ 2) ^ n * aeval ((1 - v) ^ 2 / (1 + v) ^ 2) (exAE_B n))
        =O[𝓝 0] (fun v : ℝ ↦ v ^ n) ∧
    ∀ k < n, PowerSeries.coeff k
        (IsingGalois.xi0V ^ n * aeval IsingGalois.yV ((exAE_B n).map (Int.castRingHom ℚ))) = 0 := by
  refine ⟨p2FC_aux_ht_d_eq, ?_, ?_⟩
  · have h1 : ContinuousAt (fun v : ℝ ↦ (1 - v) ^ 2 / (1 + v) ^ 2) 0 :=
      (by fun_prop : Continuous fun v : ℝ ↦ (1 - v) ^ 2).continuousAt.div
        (by fun_prop : Continuous fun v : ℝ ↦ (1 + v) ^ 2).continuousAt (by norm_num)
    have h2 : ContinuousAt (fun v : ℝ ↦ ((1 + v) ^ 2)⁻¹) 0 :=
      (by fun_prop : Continuous fun v : ℝ ↦ (1 + v) ^ 2).continuousAt.inv₀ (by norm_num)
    have hc : ContinuousAt (fun v : ℝ ↦ ((1 + v) ^ 2)⁻¹ ^ n *
        aeval ((1 - v) ^ 2 / (1 + v) ^ 2) (exAE_B n)) 0 :=
      (h2.pow n).mul ((Polynomial.continuous_aeval (exAE_B n)).continuousAt.comp h1)
    refine (p2FC_aux_ht_bdd_mul (hc.isBigO_one ℝ)
      (isBigO_refl (fun v : ℝ ↦ v ^ n) _)).congr_left fun v ↦ ?_
    ring
  · intro k hk
    rw [IsingGalois.xi0V, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff]
    intro h
    omega

/-- **(C:9-10, C:22, section 8 l.183) "The first `r` pressure polynomials determine the series
through order `r`."** As `K ↓ 0`, with `U_n = ξ₀^n B_n(y)`:
`χ₂ = 1 + 2 Σ_{n ≤ r} U_n + O(tanh^{r+1} K)`, `χ₄ = -2 - 4 Σ_{n ≤ r} (3n + 1) U_n + O(tanh^{r+1} K)`
and `ψ_3D(y, 0) = log 2 + 3K - Σ_{n ≤ r} U_n/n + O(tanh^{r+1} K)`. -/
theorem p2FC_ht_truncation (r : ℕ) :
    ((fun K : ℝ ↦ p2M_chi 2 K - (1 + 2 * ∑ n ∈ Finset.Icc 1 r,
        exAE_d K ^ n * aeval (exAE_y K) (exAE_B n)))
      =O[𝓝[≥] 0] fun K : ℝ ↦ Real.tanh K ^ (r + 1)) ∧
    ((fun K : ℝ ↦ p2M_chi 4 K - (-2 - 4 * ∑ n ∈ Finset.Icc 1 r,
        (3 * (n : ℝ) + 1) * (exAE_d K ^ n * aeval (exAE_y K) (exAE_B n))))
      =O[𝓝[≥] 0] fun K : ℝ ↦ Real.tanh K ^ (r + 1)) ∧
    ((fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0 - (Real.log 2 + 3 * K - ∑ n ∈ Finset.Icc 1 r,
        exAE_d K ^ n * aeval (exAE_y K) (exAE_B n) / n))
      =O[𝓝[≥] 0] fun K : ℝ ↦ Real.tanh K ^ (r + 1)) := by
  have hU : ∀ K : ℝ, 0 ≤ K → ∀ n : ℕ,
      |exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))| ≤
        (227 * Real.tanh K) ^ (n + 1) ∧
      (227 * Real.tanh K) ^ (n + 1) ≤ (908 * Real.tanh K) ^ (n + 1) := fun K hK n ↦
    ⟨(p2FC_aux_ht_term K hK (n + 1)).2.2, pow_le_pow_left₀
      (by have := p2FC_aux_ht_tanh_nonneg hK; positivity)
      (by have := p2FC_aux_ht_tanh_nonneg hK; linarith) _⟩
  have hξ : ∀ K : ℝ, 0 ≤ K → 908 * Real.tanh K ≤ 1 / 2 → 227 * exAE_d K < 1 := fun K hK h ↦ by
    have := (p2FC_aux_ht_term K hK 0).2.1
    linarith
  refine ⟨p2FC_aux_ht_bigO _ r 2 fun K hK hK' ↦ ?_, p2FC_aux_ht_bigO _ r (-4) fun K hK hK' ↦ ?_,
    p2FC_aux_ht_bigO _ r (-1) fun K hK hK' ↦ ?_⟩
  · obtain ⟨-, ⟨r2, -⟩, -⟩ := p2Z_ht_cumulants K hK (hξ K hK hK')
    refine ⟨fun n ↦ exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)),
      fun n ↦ (hU K hK n).1.trans (hU K hK n).2, ?_⟩
    rw [r2]
    simp only [p2FC_aux_ht_Icc]
    ring
  · obtain ⟨-, -, r4, -⟩ := p2Z_ht_cumulants K hK (hξ K hK hK')
    refine ⟨fun n ↦ (3 * ((n : ℝ) + 1) + 1) *
      (exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))), fun n ↦ ?_, ?_⟩
    · have ht := p2FC_aux_ht_tanh_nonneg hK
      rw [abs_mul, abs_of_nonneg (by positivity), show (908 * Real.tanh K) ^ (n + 1) =
        4 ^ (n + 1) * (227 * Real.tanh K) ^ (n + 1) by rw [← mul_pow]; ring]
      exact mul_le_mul (p2FC_aux_ht_lin_le n) (hU K hK n).1 (abs_nonneg _) (by positivity)
    · rw [r4]
      simp only [p2FC_aux_ht_Icc]
      push_cast
      ring
  · have hy : exAE_y K ∈ Set.Ioc (0 : ℝ) 1 := by
      refine ⟨Real.exp_pos _, ?_⟩
      rw [exAE_y, Real.exp_le_one_iff]
      linarith
    have hterm : ∀ n : ℕ, (1 - exAE_y K) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) *
        aeval (exAE_y K) (exAE_B (n + 1)) =
        exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)) / ((n : ℝ) + 1) := fun n ↦ by
      rw [exAE_d, div_pow]
      field_simp
    refine ⟨fun n ↦ (1 - exAE_y K) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) *
      aeval (exAE_y K) (exAE_B (n + 1)), fun n ↦ ?_, ?_⟩
    · dsimp only
      rw [hterm, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      refine (div_le_self (abs_nonneg _) (by linarith [n.cast_nonneg (α := ℝ)])).trans ?_
      exact (hU K hK n).1.trans (hU K hK n).2
    · rw [p2F_cor_zero.2.1 _ hy]
      simp only [p2FC_aux_ht_Icc, hterm, Nat.cast_add, Nat.cast_one]
      rw [exAE_y, Real.log_exp]
      ring

/-- **(C:40)** `sech^{2n} h = 1 - n h² + n(3n + 1) h⁴/6 + O(h⁶)`. -/
theorem p2FC_sech_expansion (n : ℕ) :
    (fun h : ℝ ↦ ((Real.cosh h ^ 2)⁻¹) ^ n -
        (1 - n * h ^ 2 + n * (3 * n + 1) * h ^ 4 / 6)) =O[𝓝 0] fun h : ℝ ↦ h ^ 6 := by
  induction n with
  | zero =>
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul, sub_zero, zero_div, add_zero, sub_self]
    exact isBigO_zero _ _
  | succ n ih =>
    have hs : (fun h : ℝ ↦ (Real.cosh h ^ 2)⁻¹) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      ((Real.continuous_cosh.pow 2).continuousAt.inv₀ (by simp)).isBigO_one ℝ
    have hQ : (fun h : ℝ ↦ 1 - n * h ^ 2 + n * (3 * n + 1) * h ^ 4 / 6) =O[𝓝 0]
        fun _ ↦ (1 : ℝ) :=
      (by fun_prop : Continuous fun h : ℝ ↦
        1 - n * h ^ 2 + n * (3 * n + 1) * h ^ 4 / 6).continuousAt.isBigO_one ℝ
    have hR : (fun h : ℝ ↦ n * (3 * n + 1) / 9 * h ^ 2 - n * (3 * n + 1) / 6 - 2 * n / 3)
        =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      (by fun_prop : Continuous fun h : ℝ ↦
        n * (3 * n + 1) / 9 * h ^ 2 - n * (3 * n + 1) / 6 - 2 * n / 3).continuousAt.isBigO_one ℝ
    have h := (p2FC_aux_ht_bdd_mul hs ih).add ((p2FC_aux_ht_bdd_mul hQ p2FC_aux_ht_sech_sq).add
      (p2FC_aux_ht_bdd_mul hR (isBigO_refl (fun h : ℝ ↦ h ^ 6) _)))
    refine h.congr_left fun h ↦ ?_
    push_cast
    ring

/-- **(C:53-54)** "the combination in (eq:critical-magnetic) starts with
`Y = 1 + 12v + 78v² + O(v³)`": `Y = -χ₄/(2χ₂²)` as `K ↓ 0`, `v = tanh K`. -/
theorem p2FC_ht_Y :
    (fun K : ℝ ↦ -p2M_chi 4 K / (2 * p2M_chi 2 K ^ 2) -
        (1 + 12 * Real.tanh K + 78 * Real.tanh K ^ 2))
      =O[𝓝[≥] 0] fun K : ℝ ↦ Real.tanh K ^ 3 :=
  p2FC_aux_ht_Y_alg Real.tanh (p2M_chi 2) (p2M_chi 4) p2FC_aux_ht_tanh_tendsto p2V_ht_chi.1
    p2V_ht_chi.2

end Ising3D

end
