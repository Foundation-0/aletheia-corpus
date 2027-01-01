import Ising.Shared.HighField.Virial.Series

/-!
# Evaluating rational power series at small real numbers

The calculus used to pass from the formal identity `eq:bertin` (`bridge_prop41`) to an identity
of real numbers on an interval `0 < s < s₀` (Appendix C.1 of
`manuscript/ising_obstructions_combined.tex`, l.2880-2905).

* `combRB_eval F s v`: the rational power series `F` converges absolutely at the real number `s`
  and its sum is `v`. It is the real form of the library's `BlockEqSeriesEval`
  (`combRB_eval_iff`), from which sums, products and powers are inherited
  (`combRB_eval_add`, `combRB_eval_mul`, `combRB_eval_pow`).
* `combRB_eval_expand`: `F(X^d)` at `s` is `F` at `s^d`.
* `combRB_inv_summable`: the inverse of a convergent series with nonzero constant term is
  convergent (a majorant induction on the recursion for the coefficients of `F⁻¹`).
* `combRB_germ F f`: `F` converges absolutely at every `s` near `0`, with sum `f s`; germs are
  closed under sums, products, powers, inverses (`combRB_germ_inv`), `X ↦ X^d`
  (`combRB_germ_expand`) and under substitution into a convergent series
  (`combRB_germ_subst`, from `blockEq_series_subst`); the majorant of a germ without constant
  term is small near `0` (`combRB_germ_small`).
-/

open Filter Topology
open scoped PowerSeries
open PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Evaluation at a real point -/

/-- The image of a rational power series in `ℂ⟦X⟧`, as a ring homomorphism. -/
def combRB_cx : ℚ⟦X⟧ →+* ℂ⟦X⟧ := PowerSeries.map (algebraMap ℚ ℂ)

/-- The coefficients of the image in `ℂ⟦X⟧` are the casts of the rational coefficients. -/
theorem combRB_cx_coeff (F : ℚ⟦X⟧) (n : ℕ) :
    coeff n (combRB_cx F) = ((coeff n F : ℚ) : ℂ) := by
  simp [combRB_cx]

/-- The image in `ℂ⟦X⟧` of a series without constant term has no constant term. -/
theorem combRB_cx_constantCoeff {F : ℚ⟦X⟧} (h : constantCoeff F = 0) :
    constantCoeff (combRB_cx F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, combRB_cx_coeff, coeff_zero_eq_constantCoeff_apply,
    h, Rat.cast_zero]

/-- The rational power series `F` converges absolutely at the real number `s`, with sum `v`:
`Σ_n |F_n| |s|ⁿ < ∞` and `Σ_n F_n sⁿ = v`. -/
def combRB_eval (F : ℚ⟦X⟧) (s v : ℝ) : Prop :=
  Summable (fun n ↦ |((coeff n F : ℚ) : ℝ)| * |s| ^ n) ∧
    HasSum (fun n ↦ ((coeff n F : ℚ) : ℝ) * s ^ n) v

/-- The complex majorant of the image of `F` at a real point is the real majorant. -/
theorem combRB_cx_majorant (F : ℚ⟦X⟧) (s : ℝ) :
    (fun n ↦ ‖coeff n (combRB_cx F)‖ * ‖(s : ℂ)‖ ^ n) =
      fun n ↦ |((coeff n F : ℚ) : ℝ)| * |s| ^ n := by
  funext n
  rw [combRB_cx_coeff, Complex.norm_ratCast, Complex.norm_real, Real.norm_eq_abs]

/-- Real evaluation is the library's complex evaluation `BlockEqSeriesEval` of the image in
`ℂ⟦X⟧` at the real point. -/
theorem combRB_eval_iff (F : ℚ⟦X⟧) (s v : ℝ) :
    combRB_eval F s v ↔ BlockEqSeriesEval (combRB_cx F) (s : ℂ) (v : ℂ) := by
  have h2 : (fun n ↦ coeff n (combRB_cx F) * (s : ℂ) ^ n) =
      fun n ↦ ((((coeff n F : ℚ) : ℝ) * s ^ n : ℝ) : ℂ) := by
    funext n
    rw [combRB_cx_coeff]
    push_cast
    rfl
  rw [combRB_eval, BlockEqSeriesEval, combRB_cx_majorant, h2, Complex.hasSum_ofReal]

/-- The sum of a convergent series is unique. -/
theorem combRB_eval_unique {F : ℚ⟦X⟧} {s a b : ℝ} (ha : combRB_eval F s a)
    (hb : combRB_eval F s b) : a = b :=
  ha.2.unique hb.2

/-- Evaluation is multiplicative (Cauchy product). -/
theorem combRB_eval_mul {F G : ℚ⟦X⟧} {s a b : ℝ} (hF : combRB_eval F s a)
    (hG : combRB_eval G s b) : combRB_eval (F * G) s (a * b) := by
  rw [combRB_eval_iff] at hF hG ⊢
  rw [map_mul, Complex.ofReal_mul]
  exact blockEq_series_eval_mul hF hG

/-- Evaluation is additive. -/
theorem combRB_eval_add {F G : ℚ⟦X⟧} {s a b : ℝ} (hF : combRB_eval F s a)
    (hG : combRB_eval G s b) : combRB_eval (F + G) s (a + b) := by
  rw [combRB_eval_iff] at hF hG ⊢
  rw [map_add, Complex.ofReal_add]
  exact blockEq_series_eval_add hF hG

/-- The series `1` evaluates to `1`. -/
theorem combRB_eval_one (s : ℝ) : combRB_eval 1 s 1 := by
  rw [combRB_eval_iff, map_one, Complex.ofReal_one]
  exact blockEq_series_eval_one _

/-- The series `X` evaluates to `s`. -/
theorem combRB_eval_X (s : ℝ) : combRB_eval X s s := by
  have h : combRB_cx X = X := PowerSeries.map_X _
  rw [combRB_eval_iff, h]
  exact blockEq_series_eval_X _

/-- Evaluation commutes with powers. -/
theorem combRB_eval_pow {F : ℚ⟦X⟧} {s a : ℝ} (hF : combRB_eval F s a) (k : ℕ) :
    combRB_eval (F ^ k) s (a ^ k) := by
  rw [combRB_eval_iff] at hF ⊢
  rw [map_pow, Complex.ofReal_pow]
  exact blockEq_series_eval_pow hF k

/-- The value of an evaluation is bounded by the majorant. -/
theorem combRB_eval_abs_le {F : ℚ⟦X⟧} {s v : ℝ} (h : combRB_eval F s v) :
    |v| ≤ ∑' n, |((coeff n F : ℚ) : ℝ)| * |s| ^ n := by
  have h1 := blockEq_series_eval_norm_le ((combRB_eval_iff F s v).1 h)
  rwa [combRB_cx_majorant, Complex.norm_real, Real.norm_eq_abs] at h1

/-- A series whose majorant converges at radius `r` converges absolutely at every `s` with
`|s| ≤ r`. -/
theorem combRB_eval_of_summable {F : ℚ⟦X⟧} {r : ℝ}
    (hF : Summable fun n ↦ |((coeff n F : ℚ) : ℝ)| * r ^ n) {s : ℝ} (hs : |s| ≤ r) :
    combRB_eval F s (∑' n, ((coeff n F : ℚ) : ℝ) * s ^ n) := by
  have h1 : Summable fun n ↦ |((coeff n F : ℚ) : ℝ)| * |s| ^ n :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs n) (abs_nonneg _))
      hF
  refine ⟨h1, Summable.hasSum (Summable.of_norm ?_)⟩
  simpa only [norm_mul, norm_pow, Real.norm_eq_abs] using h1

/-- **Evaluation of `F(X^d)`**: if `F` converges absolutely at `s^d` with sum `v`, then
`F(X^d)` converges absolutely at `s` with the same sum. -/
theorem combRB_eval_expand {F : ℚ⟦X⟧} {d : ℕ} (hd : d ≠ 0) {s v : ℝ}
    (h : combRB_eval F (s ^ d) v) : combRB_eval (PowerSeries.expand d hd F) s v := by
  have hinj : Function.Injective fun m : ℕ ↦ d * m := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) hab
  have hz : ∀ n ∉ Set.range (fun m : ℕ ↦ d * m),
      coeff n (PowerSeries.expand d hd F) = 0 := by
    intro n hn
    refine coeff_expand_of_not_dvd d hd F fun hdvd ↦ hn ?_
    obtain ⟨m, rfl⟩ := hdvd
    exact ⟨m, rfl⟩
  constructor
  · refine (hinj.summable_iff fun n hn ↦ ?_).1 ?_
    · rw [hz n hn]
      simp
    · refine h.1.congr fun m ↦ ?_
      simp only [Function.comp_apply]
      rw [coeff_expand_mul, abs_pow, pow_mul]
  · refine (hinj.hasSum_iff fun n hn ↦ ?_).1 ?_
    · rw [hz n hn]
      simp
    · refine h.2.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply]
      rw [coeff_expand_mul, pow_mul]

/-! ### Inverses -/

/-- **The inverse of a convergent series is convergent.** If `F` has nonzero constant term and
its majorant converges at a radius `r > 0`, then the majorant of `F⁻¹` converges at some radius
`ρ > 0`: with `c = |F₀|` and `ρ₁` so small that `Σ_{j ≥ 1} |F_j| ρ₁^j ≤ c/2`, the recursion
`F₀ H_{n+1} = -Σ_{i+j=n} F_{i+1} H_j` for `H = F⁻¹` gives `|H_n| ρ₁ⁿ ≤ 1/c` by induction. -/
theorem combRB_inv_summable {F : ℚ⟦X⟧} (hc : constantCoeff F ≠ 0) {r : ℝ} (hr : 0 < r)
    (hF : Summable fun n ↦ |((coeff n F : ℚ) : ℝ)| * r ^ n) :
    ∃ ρ : ℝ, 0 < ρ ∧ Summable fun n ↦ |((coeff n F⁻¹ : ℚ) : ℝ)| * ρ ^ n := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun n ↦ |((coeff n F : ℚ) : ℝ)| := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = |((constantCoeff F : ℚ) : ℝ)| := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hcdef]
    exact abs_pos.2 (by exact_mod_cast hc)
  have hF' : Summable fun n ↦ a n * r ^ n := by
    rw [ha]
    exact hF
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑' n, a n * r ^ n := ⟨_, rfl⟩
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ by
    rw [ha]
    exact abs_nonneg _
  have har0 : ∀ n, 0 ≤ a n * r ^ n := fun n ↦ mul_nonneg (ha0 n) (pow_nonneg hr.le n)
  have ha00 : a 0 = c := by
    simp only [ha, hcdef, coeff_zero_eq_constantCoeff_apply]
  have hcM : c ≤ M := by
    have h := hF'.sum_le_tsum (Finset.range 1) (fun i _ ↦ har0 i)
    rw [Finset.sum_range_one, pow_zero, mul_one, ha00] at h
    rw [hM]
    exact h
  have hM0 : 0 < M := hc0.trans_le hcM
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r * c / (2 * M) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    positivity
  have hρr : ρ ≤ r := by
    rw [hρ, div_le_iff₀ (by positivity)]
    nlinarith
  -- the tail of the majorant at `ρ` is at most `c / 2`
  have htail : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), a (k + 1) * ρ ^ (k + 1) ≤ c / 2 := by
    intro n
    have h1 : ∀ k : ℕ, a (k + 1) * ρ ^ (k + 1) ≤ ρ / r * (a (k + 1) * r ^ (k + 1)) := by
      intro k
      have h2 : ρ ^ k ≤ r ^ k := pow_le_pow_left₀ hρ0.le hρr k
      have h3 : ρ / r * (a (k + 1) * r ^ (k + 1)) = a (k + 1) * (ρ * r ^ k) := by
        field_simp
        ring
      rw [h3, pow_succ, mul_comm (ρ ^ k) ρ]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hρ0.le) (ha0 _)
    calc ∑ k ∈ Finset.range (n + 1), a (k + 1) * ρ ^ (k + 1)
        ≤ ∑ k ∈ Finset.range (n + 1), ρ / r * (a (k + 1) * r ^ (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ h1 k
      _ = ρ / r * ∑ k ∈ Finset.range (n + 1), a (k + 1) * r ^ (k + 1) := by
          rw [Finset.mul_sum]
      _ ≤ ρ / r * M := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h4 := hF'.sum_le_tsum (Finset.range (n + 1 + 1)) (fun i _ ↦ har0 i)
          rw [Finset.sum_range_succ', ← hM] at h4
          linarith [har0 0]
      _ = c / 2 := by
          rw [hρ]
          field_simp
  -- the majorant induction
  have hmul : F * F⁻¹ = 1 := PowerSeries.mul_inv_cancel F hc
  have hbound : ∀ n : ℕ, |((coeff n F⁻¹ : ℚ) : ℝ)| * ρ ^ n ≤ c⁻¹ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero =>
        rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, pow_zero, mul_one,
          Rat.cast_inv, abs_inv, hcdef]
      | succ n =>
        have h1 := congrArg (coeff (n + 1)) hmul
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_one] at h1
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h1
        have h2 := congrArg (fun q : ℚ ↦ (q : ℝ)) h1
        simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_zero] at h2
        have h3 : ((coeff 0 F : ℚ) : ℝ) * ((coeff (n + 1) F⁻¹ : ℚ) : ℝ) =
            -∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              ((coeff (p.1 + 1) F : ℚ) : ℝ) * ((coeff p.2 F⁻¹ : ℚ) : ℝ) := by
          linarith
        have h4 : c * (|((coeff (n + 1) F⁻¹ : ℚ) : ℝ)| * ρ ^ (n + 1)) ≤ 1 / 2 := by
          calc c * (|((coeff (n + 1) F⁻¹ : ℚ) : ℝ)| * ρ ^ (n + 1))
              = |((coeff 0 F : ℚ) : ℝ) * ((coeff (n + 1) F⁻¹ : ℚ) : ℝ)| * ρ ^ (n + 1) := by
                rw [abs_mul, hcdef, coeff_zero_eq_constantCoeff_apply]
                ring
            _ ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
                  a (p.1 + 1) * |((coeff p.2 F⁻¹ : ℚ) : ℝ)|) * ρ ^ (n + 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0.le _)
                rw [h3, abs_neg]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [abs_mul, ha]
            _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
                  (a (p.1 + 1) * ρ ^ (p.1 + 1)) * (|((coeff p.2 F⁻¹ : ℚ) : ℝ)| * ρ ^ p.2) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun p hp ↦ ?_
                rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
                ring
            _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
                  (a (p.1 + 1) * ρ ^ (p.1 + 1)) * c⁻¹ :=
                Finset.sum_le_sum fun p hp ↦ by
                  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
                  exact mul_le_mul_of_nonneg_left (ih p.2 (by omega))
                    (mul_nonneg (ha0 _) (pow_nonneg hρ0.le _))
            _ = (∑ k ∈ Finset.range (n + 1), a (k + 1) * ρ ^ (k + 1)) * c⁻¹ := by
                rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun i _ ↦ (a (i + 1) * ρ ^ (i + 1)) * c⁻¹) n, Finset.sum_mul]
            _ ≤ c / 2 * c⁻¹ :=
                mul_le_mul_of_nonneg_right (htail n) (inv_nonneg.2 hc0.le)
            _ = 1 / 2 := by
                field_simp
        have h5 : |((coeff (n + 1) F⁻¹ : ℚ) : ℝ)| * ρ ^ (n + 1) ≤ 1 / 2 * c⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hc0, mul_comm]
          exact h4
        refine h5.trans ?_
        have : 0 ≤ c⁻¹ := inv_nonneg.2 hc0.le
        linarith
  refine ⟨ρ / 2, half_pos hρ0, ?_⟩
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).mul_left c⁻¹)
  have e : |((coeff n F⁻¹ : ℚ) : ℝ)| * (ρ / 2) ^ n =
      |((coeff n F⁻¹ : ℚ) : ℝ)| * ρ ^ n * (1 / 2) ^ n := by
    rw [div_pow, one_div_pow]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (hbound n) (by positivity)

/-! ### Germs of convergent series -/

/-- The rational power series `F` converges absolutely at every real `s` near `0`, and its sum
there is `f s`. -/
def combRB_germ (F : ℚ⟦X⟧) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ s in 𝓝 (0 : ℝ), combRB_eval F s (f s)

/-- A germ may be replaced by a function equal to it near `0`. -/
theorem combRB_germ_congr {F : ℚ⟦X⟧} {f g : ℝ → ℝ} (h : combRB_germ F f)
    (hfg : ∀ᶠ s in 𝓝 (0 : ℝ), f s = g s) : combRB_germ F g := by
  filter_upwards [h, hfg] with s h1 h2
  rwa [← h2]

/-- The majorant of a germ converges at some positive radius. -/
theorem combRB_germ_summable {F : ℚ⟦X⟧} {f : ℝ → ℝ} (h : combRB_germ F f) :
    ∃ r : ℝ, 0 < r ∧ Summable fun n ↦ |((coeff n F : ℚ) : ℝ)| * r ^ n := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have h1 := (hball (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith)).1
  rwa [abs_of_pos (half_pos hε)] at h1

/-- A series whose majorant converges at a positive radius is a germ, with its sum. -/
theorem combRB_germ_of_summable {F : ℚ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hF : Summable fun n ↦ |((coeff n F : ℚ) : ℝ)| * r ^ n) :
    combRB_germ F fun s ↦ ∑' n, ((coeff n F : ℚ) : ℝ) * s ^ n := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  exact combRB_eval_of_summable hF hs.le

/-- Germs are closed under products. -/
theorem combRB_germ_mul {F G : ℚ⟦X⟧} {f g : ℝ → ℝ} (hF : combRB_germ F f)
    (hG : combRB_germ G g) : combRB_germ (F * G) fun s ↦ f s * g s := by
  filter_upwards [hF, hG] with s h1 h2
  exact combRB_eval_mul h1 h2

/-- Germs are closed under sums. -/
theorem combRB_germ_add {F G : ℚ⟦X⟧} {f g : ℝ → ℝ} (hF : combRB_germ F f)
    (hG : combRB_germ G g) : combRB_germ (F + G) fun s ↦ f s + g s := by
  filter_upwards [hF, hG] with s h1 h2
  exact combRB_eval_add h1 h2

/-- The germ of the series `1`. -/
theorem combRB_germ_one : combRB_germ 1 fun _ ↦ 1 :=
  Eventually.of_forall fun s ↦ combRB_eval_one s

/-- The germ of the series `X`. -/
theorem combRB_germ_X : combRB_germ X fun s ↦ s :=
  Eventually.of_forall fun s ↦ combRB_eval_X s

/-- Germs are closed under powers. -/
theorem combRB_germ_pow {F : ℚ⟦X⟧} {f : ℝ → ℝ} (hF : combRB_germ F f) (k : ℕ) :
    combRB_germ (F ^ k) fun s ↦ f s ^ k :=
  hF.mono fun _ h ↦ combRB_eval_pow h k

/-- **Germs are closed under inverses**: if `F` has nonzero constant term and sum `f` near `0`,
then `F⁻¹` converges near `0` with sum `1 / f`. -/
theorem combRB_germ_inv {F : ℚ⟦X⟧} {f : ℝ → ℝ} (h : combRB_germ F f)
    (hc : constantCoeff F ≠ 0) : combRB_germ F⁻¹ fun s ↦ (f s)⁻¹ := by
  obtain ⟨r, hr, hF⟩ := combRB_germ_summable h
  obtain ⟨ρ, hρ, hH⟩ := combRB_inv_summable hc hr hF
  filter_upwards [h, combRB_germ_of_summable hρ hH] with s h1 h2
  have h3 := combRB_eval_mul h2 h1
  rw [PowerSeries.inv_mul_cancel F hc] at h3
  have h4 := combRB_eval_unique h3 (combRB_eval_one s)
  rw [← eq_inv_of_mul_eq_one_left h4]
  exact h2

/-- **Germs are closed under `X ↦ X^d`**: if `F` has sum `f` near `0`, then `F(X^d)` has sum
`s ↦ f (s^d)` near `0`. -/
theorem combRB_germ_expand {F : ℚ⟦X⟧} {f : ℝ → ℝ} (h : combRB_germ F f) {d : ℕ}
    (hd : d ≠ 0) : combRB_germ (PowerSeries.expand d hd F) fun s ↦ f (s ^ d) := by
  have ht : Tendsto (fun s : ℝ ↦ s ^ d) (𝓝 0) (𝓝 0) := by
    have h0 := (continuous_pow d (M := ℝ)).tendsto 0
    rwa [zero_pow hd] at h0
  exact (ht.eventually h).mono fun s hs ↦ combRB_eval_expand hd hs

/-- The majorant of a germ without constant term is small near `0`. -/
theorem combRB_germ_small {F : ℚ⟦X⟧} {f : ℝ → ℝ} (h : combRB_germ F f)
    (h0 : constantCoeff F = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∑' n, |((coeff n F : ℚ) : ℝ)| * |s| ^ n < ε := by
  obtain ⟨r, hr, hF⟩ := combRB_germ_summable h
  have hp : Summable fun n ↦ ‖coeff n (combRB_cx F)‖ * r ^ n := by
    refine hF.congr fun n ↦ ?_
    rw [combRB_cx_coeff, Complex.norm_ratCast]
  have h1 := blockEq_series_maj_small (combRB_cx_constantCoeff h0) hr hp hε
  have h2 : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝 0) (𝓝 0) := by
    have h3 := Complex.continuous_ofReal.tendsto 0
    rwa [Complex.ofReal_zero] at h3
  filter_upwards [h2.eventually h1] with s hs
  have h4 := hs.2
  rwa [combRB_cx_majorant] at h4

/-- **Germs are closed under substitution into a convergent series**: let `T` have no constant
term and sum `t` near `0`, and let the majorant of `G` converge at a radius `ρ > 0`. Then the
formal composition `G(T)` converges near `0`, with sum `s ↦ Σ_k G_k (t s)^k`. -/
theorem combRB_germ_subst {T : ℚ⟦X⟧} {t : ℝ → ℝ} (hT : combRB_germ T t)
    (hT0 : constantCoeff T = 0) {G : ℚ⟦X⟧} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : Summable fun k ↦ |((coeff k G : ℚ) : ℝ)| * ρ ^ k) :
    combRB_germ (G.subst T) fun s ↦ ∑' k, ((coeff k G : ℚ) : ℝ) * t s ^ k := by
  filter_upwards [hT, combRB_germ_small hT hT0 hρ] with s h1 h2
  have h1' := (combRB_eval_iff T s (t s)).1 h1
  have hmaj : (∑' n, ‖coeff n (combRB_cx T)‖ * ‖(s : ℂ)‖ ^ n) =
      ∑' n, |((coeff n T : ℚ) : ℝ)| * |s| ^ n := by
    rw [combRB_cx_majorant]
  have hm0 : 0 ≤ ∑' n, |((coeff n T : ℚ) : ℝ)| * |s| ^ n :=
    tsum_nonneg fun n ↦ by positivity
  have hf : Summable fun k ↦ ‖coeff k (combRB_cx G)‖ *
      (∑' n, ‖coeff n (combRB_cx T)‖ * ‖(s : ℂ)‖ ^ n) ^ k := by
    rw [hmaj]
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hm0 k))
      (fun k ↦ ?_) hG
    rw [combRB_cx_coeff, Complex.norm_ratCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 h2.le k) (abs_nonneg _)
  obtain ⟨h3, h4⟩ := blockEq_series_subst (combRB_cx_constantCoeff hT0) h1'.1 hf
  have hsub : (combRB_cx G).subst (combRB_cx T) = combRB_cx (G.subst T) :=
    (PowerSeries.map_subst (HasSubst.of_constantCoeff_zero' hT0) G).symm
  rw [hsub] at h3 h4
  rw [combRB_eval_iff]
  refine ⟨h3, ?_⟩
  convert h4 using 1
  rw [h1'.2.tsum_eq, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [combRB_cx_coeff]
  push_cast
  rfl

end

end Ising3D
