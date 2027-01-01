import Ising.PaperII.DifferentialAlgebra.Layers.Transfer
import Ising.PaperII.Moments.Recovery.Height

set_option autoImplicit false

/-!
# Paper II, Appendix I: `𝓕` and `𝓑` are differentially transcendental in `ξ`

Source: App. I l.177-199 (cor:DTkernels), l.254-257, l.267-271 (cor:fieldext), l.295-314
(cor:transcendental-y).

The paper proves the statement over `E₀ = ℂ((y))` and extends it to other fields of constants
by a minor argument. Here both series are considered at a point `y₀` of a ring `E`
(`p2Q_calF E y₀`, `p2Q_calB E y₀`), and one statement covers all cases:

* `p2Q_kernels_transcendental`: for every domain `R ⊇ ℚ` and every `y₀ ∈ R` transcendental
  over `ℚ`, neither `𝓕(ξ, y₀)` nor `𝓑(ξ, y₀)` is differentially algebraic over `R[ξ]`.

The corollaries of the paper are the instances `R = k((y))`, `y₀ = y` (`p2Q_DTkernels`),
`R = E' ⊇ k(y)`, `y₀ = y` (`p2Q_fieldext`) and `R = ℂ` (`p2Q_transcendental_y`), each in the
field form of the paper. The minor argument itself is in `P2QMinor.lean`.

* `p2Q_DAlg_fser_of_calF` (App. I l.192-196) and `p2Q_DAlg_calF_of_calB` (l.196-199) are the
  two steps of the proof of cor:DTkernels.
* `p2Q_holomorphic_germs` (l.313-314): for every complex `y₀` both series define holomorphic
  germs at `ξ = 0`.
-/

open PowerSeries
open scoped Polynomial

namespace Ising3D

noncomputable section

/-! ## The two steps of the proof of cor:DTkernels -/

/-- `log(1 + t)` is differentially algebraic, because `(1 + t) ∂_t log(1 + t) = 1`. -/
theorem p2Q_DAlg_log (E : Type*) [Field E] [CharZero E] : p2Q_DAlg (PowerSeries.log E) := by
  refine p2Q_DAlg_primitive (p2Q_DAlg_of_mul (p2Q_one_add_X_isUnit E).ne_zero
    (p2Q_DAlg_add p2Q_DAlg_one p2Q_DAlg_X) ?_)
  rw [mul_comm, PowerSeries.derivative_log_mul_one_add_X]
  exact p2Q_DAlg_one

/-- **First step** (audit I.22; App. I l.192-196). Let `E` be a field of characteristic zero
and `y₀ ≠ 1`. An algebraic differential equation for `𝓕(ξ, y₀)` in `ξ` gives one for its
composite with `ξ = (1 - y₀) t/(1 + t)²`, and then `f = log(1+t) - 𝓕(ξ(t), y₀)` is
differentially algebraic in `t`. -/
theorem p2Q_DAlg_fser_of_calF {E : Type*} [Field E] [CharZero E] {y₀ : E} (hy : y₀ ≠ 1)
    (h : p2Q_DAlg (p2Q_calF E y₀)) :
    p2Q_DAlg ((p2Q_calF E y₀).subst (p2Q_xi E (1 - y₀)) : E⟦X⟧) ∧
      p2Q_DAlg (p2Q_fser E y₀) := by
  have h1 := (p2Q_DAlg_subst_xi_iff (sub_ne_zero.mpr hy.symm) (p2Q_calF E y₀)).mpr h
  refine ⟨h1, ?_⟩
  rw [p2Q_ftransform]
  exact p2Q_DAlg_sub (p2Q_DAlg_log E) h1

/-- **Second step** (audit I.23; App. I l.196-199). If `𝓑(ξ, y₀)` is differentially algebraic,
so is `∂_ξ 𝓕 = 𝓑/ξ`, and an equation for this derivative is an equation for `𝓕` with
derivative orders shifted by one. -/
theorem p2Q_DAlg_calF_of_calB {E : Type*} [Field E] [CharZero E] {y₀ : E}
    (h : p2Q_DAlg (p2Q_calB E y₀)) :
    p2Q_DAlg (d⁄dX (p2Q_calF E y₀)) ∧ p2Q_DAlg (p2Q_calF E y₀) := by
  rw [p2Q_calB_eq_X_mul, p2Q_DAlg_X_mul_iff] at h
  exact ⟨h, p2Q_DAlg_primitive h⟩

/-! ## The general statement -/

/-- **The generating functions at a transcendental point** (common statement of cor:DTkernels,
cor:fieldext and cor:transcendental-y, cleared form). Let `R` be a domain containing `ℚ` and
`y₀ ∈ R` transcendental over `ℚ`. No nonzero polynomial in `Y_0, Y_1, …` with coefficients in
`R[ξ]` vanishes on the jet of `𝓕(ξ, y₀)`, and none vanishes on the jet of `𝓑(ξ, y₀)`. -/
theorem p2Q_kernels_transcendental {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] {y₀ : R}
    (hy : Transcendental ℚ y₀) :
    ¬ p2Q_DAlg (p2Q_calF R y₀) ∧ ¬ p2Q_DAlg (p2Q_calB R y₀) := by
  have hinj := IsFractionRing.injective R (FractionRing R)
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap ℚ R).injective
  have : CharZero (FractionRing R) := charZero_of_injective_algebraMap hinj
  have hy' := p2Q_transcendental_map (algebraMap R (FractionRing R)) hinj hy
  have hne : algebraMap R (FractionRing R) y₀ ≠ 1 := by
    intro h1
    rw [h1] at hy'
    exact hy' isAlgebraic_one
  have hF : ¬ p2Q_DAlg (p2Q_calF (FractionRing R) (algebraMap R (FractionRing R) y₀)) :=
    fun h ↦ p2Q_fser_transcendental hy' (p2Q_DAlg_fser_of_calF hne h).2
  have hs := p2Q_series_map (algebraMap R (FractionRing R)) y₀
  refine ⟨fun h ↦ hF ?_, fun h ↦ hF (p2Q_DAlg_calF_of_calB ?_).2⟩
  · rw [← hs.2.2]
    exact p2Q_DAlg_map _ hinj h
  · rw [← hs.2.1]
    exact p2Q_DAlg_map _ hinj h

/-- The same statement over a field `E`, in the field form of the paper: no nonzero polynomial
with coefficients in `E(ξ)` vanishes on the jet. -/
theorem p2Q_kernels_transcendental_field {E : Type*} [Field E] [Algebra ℚ E] {y₀ : E}
    (hy : Transcendental ℚ y₀) :
    ¬ p2Q_DAlgField (p2Q_calF E y₀) ∧ ¬ p2Q_DAlgField (p2Q_calB E y₀) := by
  rw [p2Q_DAlgField_iff, p2Q_DAlgField_iff]
  exact p2Q_kernels_transcendental hy

/-! ## cor:DTkernels -/

/-- **cor:DTkernels** (audit I.20; App. I l.177-180). Let `E₀ = k((y))` (`k = ℂ` in the paper,
any field of characteristic zero here). Both `𝓕` and `𝓑` are differentially transcendental in
`ξ` over `E₀(ξ)`. -/
theorem p2Q_DTkernels (k : Type*) [Field k] [CharZero k] :
    ¬ p2Q_DAlgField (p2Q_calF (LaurentSeries k) (p2Q_yL k)) ∧
      ¬ p2Q_DAlgField (p2Q_calB (LaurentSeries k) (p2Q_yL k)) :=
  p2Q_kernels_transcendental_field (p2Q_transcendental_yL k)

/-- **cor:DTkernels, cleared form**: no nonzero polynomial in `Y_0, Y_1, …` with coefficients
in `k⟦y⟧[ξ]` vanishes on the jet of `𝓕 ∈ k⟦y⟧⟦ξ⟧` or on that of `𝓑`. -/
theorem p2Q_DTkernels_cleared (k : Type*) [Field k] [CharZero k] :
    ¬ p2Q_DAlg (p2Q_calF k⟦X⟧ X) ∧ ¬ p2Q_DAlg (p2Q_calB k⟦X⟧ X) :=
  p2Q_kernels_transcendental (p2Q_transcendental_X k)

/-- **The differentiated identity** (audit I.31; App. I l.254-257): `∂_ξ 𝓕 = 𝓑/ξ` (in
`E₀((ξ))`, `E₀ = k((y))`), and this series is differentially transcendental in `ξ` over
`E₀(ξ)`. -/
theorem p2Q_derivative_transcendental (k : Type*) [Field k] [CharZero k] :
    HahnSeries.ofPowerSeries ℤ (LaurentSeries k)
        (d⁄dX (p2Q_calF (LaurentSeries k) (p2Q_yL k))) =
      HahnSeries.ofPowerSeries ℤ (LaurentSeries k) (p2Q_calB (LaurentSeries k) (p2Q_yL k)) /
        HahnSeries.ofPowerSeries ℤ (LaurentSeries k) X ∧
    ¬ p2Q_DAlgField (d⁄dX (p2Q_calF (LaurentSeries k) (p2Q_yL k))) := by
  constructor
  · rw [eq_div_iff, ← map_mul, mul_comm, ← p2Q_calB_eq_X_mul]
    intro h0
    exact X_ne_zero (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
  · rw [p2Q_DAlgField_iff]
    exact fun h ↦ (p2Q_kernels_transcendental (p2Q_transcendental_yL k)).1
      (p2Q_DAlg_primitive h)

/-! ## cor:fieldext -/

/-- The variable `y` of `k(y)` is transcendental over `ℚ`. -/
theorem p2Q_transcendental_ratFuncX (k : Type*) [Field k] [CharZero k] :
    Transcendental ℚ (RatFunc.X : RatFunc k) := by
  have h1 : Transcendental ℚ (Polynomial.X : k[X]) := by
    rw [transcendental_iff]
    intro p hp
    rw [Polynomial.aeval_X_left_eq_map] at hp
    exact (Polynomial.map_eq_zero_iff (algebraMap ℚ k).injective).mp hp
  have h2 := p2Q_transcendental_map (algebraMap k[X] (RatFunc k))
    (IsFractionRing.injective k[X] (RatFunc k)) h1
  rwa [RatFunc.algebraMap_X] at h2

/-- **cor:fieldext** (audit I.33; App. I l.267-271). For every extension field `E' ⊇ k(y)`
(`k = ℂ` in the paper; `k = ℚ` is allowed), whose elements are constants for `∂_ξ`, both
generating functions `𝓕` and `𝓑` are differentially transcendental in `ξ` over `E'(ξ)`. The
series are those over `k(y)`, with their coefficients mapped to `E'`. -/
theorem p2Q_fieldext (k : Type*) [Field k] [CharZero k] (E' : Type*) [Field E']
    [Algebra (RatFunc k) E'] :
    ¬ p2Q_DAlgField (PowerSeries.map (algebraMap (RatFunc k) E')
        (p2Q_calF (RatFunc k) RatFunc.X)) ∧
      ¬ p2Q_DAlgField (PowerSeries.map (algebraMap (RatFunc k) E')
        (p2Q_calB (RatFunc k) RatFunc.X)) := by
  have : CharZero E' :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc k) E').injective
  have hs := p2Q_series_map (algebraMap (RatFunc k) E') RatFunc.X
  rw [hs.2.1, hs.2.2]
  exact p2Q_kernels_transcendental_field (p2Q_transcendental_map _
    (algebraMap (RatFunc k) E').injective (p2Q_transcendental_ratFuncX k))

/-! ## cor:transcendental-y -/

/-- **cor:transcendental-y** (audit I.35; App. I l.295-301). For each complex `y₀`
transcendental over `ℚ`, `𝓕(ξ, y₀)` and `𝓑(ξ, y₀)` are not differentially algebraic over
`ℂ(ξ)`. -/
theorem p2Q_transcendental_y (y₀ : ℂ) (hy : Transcendental ℚ y₀) :
    ¬ p2Q_DAlgField (p2Q_calF ℂ y₀) ∧ ¬ p2Q_DAlgField (p2Q_calB ℂ y₀) :=
  p2Q_kernels_transcendental_field hy

/-- cor:transcendental-y in terms of the library's predicate `SatisfiesADE` for one-variable
complex series (a nonzero polynomial with coefficients in `ℂ[ξ]` vanishes on the jet). -/
theorem p2Q_transcendental_y_ADE (y₀ : ℂ) (hy : Transcendental ℚ y₀) :
    ¬ SatisfiesADE (p2Q_calF ℂ y₀) ∧ ¬ SatisfiesADE (p2Q_calB ℂ y₀) :=
  p2Q_kernels_transcendental hy

/-! ## The holomorphic germs (App. I l.309-314) -/

/-- Geometric bounds for the coefficients of both specialised series, from the library bound
`|[y^k] B_n| < 2^{8n}` and `deg B_n ≤ 2n`: with `M = max(1, |y₀|)`,
`|B_n(y₀)| ≤ (2n+1) 2^{8n} M^{2n} ≤ (1024 M²)^n`. (The sharper estimate with the constant
`227` of l.310-312 depends on thm:height and is not part of this stage.) -/
theorem p2Q_kernels_coeff_bound (y₀ : ℂ) (n : ℕ) :
    ‖PowerSeries.coeff n (p2Q_calB ℂ y₀)‖ ≤ (1024 * max 1 ‖y₀‖ ^ 2) ^ n ∧
      ‖PowerSeries.coeff n (p2Q_calF ℂ y₀)‖ ≤ (1024 * max 1 ‖y₀‖ ^ 2) ^ n := by
  set M := max 1 ‖y₀‖ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMy : ‖y₀‖ ≤ M := le_max_right _ _
  have hB : ‖Polynomial.aeval y₀ (exAE_B n)‖ ≤ (1024 * M ^ 2) ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [p2Q_B_zero, map_zero, norm_zero, pow_zero]
      exact zero_le_one
    · have hdeg : (exAE_B n).natDegree < 2 * n + 1 :=
        Nat.lt_succ_of_le (exAE_height_divisibility n hn).2
      rw [Polynomial.aeval_eq_sum_range' hdeg]
      have hterm : ∀ i ∈ Finset.range (2 * n + 1),
          ‖(exAE_B n).coeff i • y₀ ^ i‖ ≤ 2 ^ (8 * n) * M ^ (2 * n) := by
        intro i hi
        have hi' : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : |(((exAE_B n).coeff i : ℤ) : ℝ)| ≤ 2 ^ (8 * n) := by
          exact_mod_cast (exAF_height n hn i).1.le
        have h2 : ‖y₀‖ ^ i ≤ M ^ (2 * n) :=
          (pow_le_pow_left₀ (norm_nonneg _) hMy i).trans (pow_le_pow_right₀ hM1 hi')
        rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      refine (norm_sum_le_of_le _ hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h3 : ((2 * n + 1 : ℕ) : ℝ) ≤ 2 ^ (2 * n) := by
        exact_mod_cast (Nat.lt_two_pow_self : 2 * n < 2 ^ (2 * n))
      have h4 : (1024 * M ^ 2) ^ n = 2 ^ (2 * n) * (2 ^ (8 * n) * M ^ (2 * n)) := by
        rw [mul_pow, ← pow_mul, show (1024 : ℝ) = 2 ^ 10 by norm_num, ← pow_mul, ← mul_assoc,
          ← pow_add, show 2 * n + 8 * n = 10 * n by ring]
      rw [h4]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
  refine ⟨by rw [p2Q_calB, PowerSeries.coeff_mk]; exact hB, ?_⟩
  rw [p2Q_calF, PowerSeries.coeff_mk, norm_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans ((one_mul _).le.trans hB)
  rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
  exact Nat.cast_inv_le_one n

/-- A complex power series with geometrically bounded coefficients is the Taylor series of a
function holomorphic in a disk about the origin. -/
theorem p2Q_germ_of_bound (G : ℂ⟦X⟧) (ρ : ℝ) (hρ : 0 < ρ)
    (hG : ∀ n, ‖PowerSeries.coeff n G‖ ≤ ρ ^ n) :
    HasFPowerSeriesOnBall (fun ξ : ℂ ↦ ∑' n, PowerSeries.coeff n G * ξ ^ n)
        (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n G) 0
        (ENNReal.ofReal ρ⁻¹) ∧
      DifferentiableOn ℂ (fun ξ : ℂ ↦ ∑' n, PowerSeries.coeff n G * ξ ^ n)
        (Metric.ball 0 ρ⁻¹) := by
  set p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n G with hp
  have hρ' : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have hrad : ENNReal.ofReal ρ⁻¹ ≤ p.radius := by
    refine p.le_radius_of_bound (r := ρ⁻¹.toNNReal) 1 fun n ↦ ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hρ'.le, inv_pow]
    exact mul_inv_le_one_of_le₀ (hG n) (pow_pos hρ n).le
  have hpos : 0 < ENNReal.ofReal ρ⁻¹ := ENNReal.ofReal_pos.mpr hρ'
  have h1 := (p.hasFPowerSeriesOnBall (hpos.trans_le hrad)).mono hpos hrad
  have h2 : p.sum = fun ξ : ℂ ↦ ∑' n, PowerSeries.coeff n G * ξ ^ n := by
    funext ξ
    rw [hp]
    exact FormalMultilinearSeries.ofScalars_sum_eq _ ξ
  rw [h2] at h1
  refine ⟨h1, ?_⟩
  have h3 := h1.differentiableOn
  rwa [Metric.eball_ofReal] at h3

/-- **Both specialised series define holomorphic germs at `ξ = 0`** (audit I.37, last sentence;
App. I l.313-314). For every complex `y₀` there is a disk `|ξ| < r`, `r > 0`, on which the
sums `Σ_n [ξ^n]𝓕(·, y₀) ξ^n` and `Σ_n [ξ^n]𝓑(·, y₀) ξ^n` are holomorphic functions with these
power series expansions. -/
theorem p2Q_holomorphic_germs (y₀ : ℂ) : ∃ r : ℝ, 0 < r ∧
    ∀ G ∈ ({p2Q_calF ℂ y₀, p2Q_calB ℂ y₀} : Set ℂ⟦X⟧),
      HasFPowerSeriesOnBall (fun ξ : ℂ ↦ ∑' n, PowerSeries.coeff n G * ξ ^ n)
          (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n G) 0
          (ENNReal.ofReal r) ∧
        DifferentiableOn ℂ (fun ξ : ℂ ↦ ∑' n, PowerSeries.coeff n G * ξ ^ n)
          (Metric.ball 0 r) := by
  have hρ : 0 < 1024 * max 1 ‖y₀‖ ^ 2 := by
    have : (0 : ℝ) < max 1 ‖y₀‖ := lt_max_of_lt_left one_pos
    positivity
  refine ⟨(1024 * max 1 ‖y₀‖ ^ 2)⁻¹, inv_pos.mpr hρ, ?_⟩
  rintro G (rfl | rfl)
  · exact p2Q_germ_of_bound _ _ hρ fun n ↦ (p2Q_kernels_coeff_bound y₀ n).2
  · exact p2Q_germ_of_bound _ _ hρ fun n ↦ (p2Q_kernels_coeff_bound y₀ n).1

end

end Ising3D
