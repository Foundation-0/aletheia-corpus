import Ising.Shared.Foundations.Prelude

/-!
# Rational functions regular at a point, and series with regular coefficients

`regAt z` is the subring of `ℚ(q)` of the rational functions without a pole at `z : ℂ`
(the local ring of `ℚ[q]` at the minimal polynomial of `z` when `z` is algebraic), and
`ratEval z f` is the value of `f` at `z`. For a primitive `r`-th root of unity `ζ`, the function
`1 - q^m` is a unit of `regAt ζ` when `r ∤ m` and vanishes at `ζ` when `m = r`;
"`f` has at most a simple pole at `ζ`" is expressed as `(1 - q^r) * f ∈ regAt ζ`.

`seriesRegBelow z k f` says that the coefficients of total degree `< k` of a multivariate power
series over `ℚ(q)` are regular at `z`.
-/

open scoped Polynomial

namespace Ising3D

/-- The value at `z` of a rational function in `q` (a junk value if `z` is a pole). -/
noncomputable def ratEval (z : ℂ) (f : RatFunc ℚ) : ℂ := RatFunc.eval (algebraMap ℚ ℂ) z f

/-- The rational functions in `q` that are regular at `z`: the reduced denominator does not
vanish at `z`. -/
noncomputable def regAt (z : ℂ) : Subring (RatFunc ℚ) where
  carrier := {f | Polynomial.eval₂ (algebraMap ℚ ℂ) z f.denom ≠ 0}
  mul_mem' := by
    intro f g hf hg h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_mul_dvd f g) h
    rw [Polynomial.eval₂_mul] at this
    exact (mul_eq_zero.mp this).elim hf hg
  one_mem' := by simp
  add_mem' := by
    intro f g hf hg h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_add_dvd f g) h
    rw [Polynomial.eval₂_mul] at this
    exact (mul_eq_zero.mp this).elim hf hg
  zero_mem' := by simp
  neg_mem' := by
    intro f hf h
    have hneg : -f = RatFunc.C (-1) * f := by simp
    rw [hneg] at h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_mul_dvd (RatFunc.C (-1)) f) h
    rw [RatFunc.denom_C, one_mul] at this
    exact hf this

/-- Membership in `regAt z`: the reduced denominator does not vanish at `z`. -/
theorem mem_regAt_iff {z : ℂ} {f : RatFunc ℚ} :
    f ∈ regAt z ↔ Polynomial.aeval z f.denom ≠ 0 := by
  rw [Polynomial.aeval_def]
  rfl

/-- A quotient of polynomials whose denominator does not vanish at `z` is regular at `z`. -/
theorem div_mem_regAt {z : ℂ} (p q : ℚ[X]) (hq : Polynomial.aeval z q ≠ 0) :
    algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q ∈ regAt z := by
  intro h
  apply hq
  rw [Polynomial.aeval_def]
  exact Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_div_dvd p q) h

/-- Polynomials are regular everywhere. -/
theorem algebraMap_mem_regAt (z : ℂ) (p : ℚ[X]) : algebraMap ℚ[X] (RatFunc ℚ) p ∈ regAt z := by
  change Polynomial.eval₂ (algebraMap ℚ ℂ) z (RatFunc.denom _) ≠ 0
  simp

/-- The value of a polynomial. -/
theorem ratEval_algebraMap (z : ℂ) (p : ℚ[X]) :
    ratEval z (algebraMap ℚ[X] (RatFunc ℚ) p) = Polynomial.aeval z p := by
  rw [ratEval, RatFunc.eval_algebraMap, Polynomial.aeval_def]
  rfl

/-- The variable `q` is regular everywhere. -/
theorem X_mem_regAt (z : ℂ) : (RatFunc.X : RatFunc ℚ) ∈ regAt z := by
  rw [← RatFunc.algebraMap_X]
  exact algebraMap_mem_regAt z _

/-- Constants are regular everywhere. -/
theorem C_mem_regAt (z : ℂ) (c : ℚ) : (RatFunc.C c : RatFunc ℚ) ∈ regAt z := by
  rw [← RatFunc.algebraMap_C]
  exact algebraMap_mem_regAt z _

/-- The value of `q` at `z` is `z`. -/
theorem ratEval_X (z : ℂ) : ratEval z RatFunc.X = z := RatFunc.eval_X _ _

/-- The value of a constant. -/
theorem ratEval_C (z : ℂ) (c : ℚ) : ratEval z (RatFunc.C c) = (c : ℂ) := by
  rw [ratEval, RatFunc.eval_C]
  rfl

/-- The value of `0`. -/
theorem ratEval_zero (z : ℂ) : ratEval z 0 = 0 := RatFunc.eval_zero _ _

/-- The value of `1`. -/
theorem ratEval_one (z : ℂ) : ratEval z 1 = 1 := RatFunc.eval_one _ _

/-- Evaluation is additive on regular functions. -/
theorem ratEval_add {z : ℂ} {f g : RatFunc ℚ} (hf : f ∈ regAt z) (hg : g ∈ regAt z) :
    ratEval z (f + g) = ratEval z f + ratEval z g := RatFunc.eval_add _ _ hf hg

/-- Evaluation is multiplicative on regular functions. -/
theorem ratEval_mul {z : ℂ} {f g : RatFunc ℚ} (hf : f ∈ regAt z) (hg : g ∈ regAt z) :
    ratEval z (f * g) = ratEval z f * ratEval z g := RatFunc.eval_mul _ _ hf hg

/-- Evaluation at `z` as a ring homomorphism on the functions regular at `z`. -/
noncomputable def regEval (z : ℂ) : regAt z →+* ℂ where
  toFun f := ratEval z f
  map_one' := ratEval_one z
  map_mul' f g := ratEval_mul f.2 g.2
  map_zero' := ratEval_zero z
  map_add' f g := ratEval_add f.2 g.2

/-- `regEval` is `ratEval` on the underlying rational function. -/
theorem regEval_apply (z : ℂ) (f : regAt z) : regEval z f = ratEval z f := rfl

/-- Evaluation commutes with negation on regular functions. -/
theorem ratEval_neg {z : ℂ} {f : RatFunc ℚ} (hf : f ∈ regAt z) :
    ratEval z (-f) = -ratEval z f := by
  have h : ratEval z (f + -f) = 0 := by rw [add_neg_cancel, ratEval_zero]
  rw [ratEval_add hf (Subring.neg_mem _ hf)] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Evaluation commutes with subtraction on regular functions. -/
theorem ratEval_sub {z : ℂ} {f g : RatFunc ℚ} (hf : f ∈ regAt z) (hg : g ∈ regAt z) :
    ratEval z (f - g) = ratEval z f - ratEval z g := by
  rw [sub_eq_add_neg, ratEval_add hf (Subring.neg_mem _ hg), ratEval_neg hg, sub_eq_add_neg]

/-- Evaluation commutes with powers on regular functions. -/
theorem ratEval_pow {z : ℂ} {f : RatFunc ℚ} (hf : f ∈ regAt z) (n : ℕ) :
    ratEval z (f ^ n) = ratEval z f ^ n := by
  induction n with
  | zero => simp [ratEval_one]
  | succ n ih => rw [pow_succ, pow_succ, ratEval_mul (Subring.pow_mem _ hf n) hf, ih]

/-- Evaluation commutes with finite sums of regular functions. -/
theorem ratEval_sum {z : ℂ} {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ s, f i ∈ regAt z) : ratEval z (∑ i ∈ s, f i) = ∑ i ∈ s, ratEval z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratEval_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ regAt z := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ratEval_add (hf a (Finset.mem_insert_self a s)) (Subring.sum_mem _ hs), ih hs]

/-- Evaluation commutes with finite products of regular functions. -/
theorem ratEval_prod {z : ℂ} {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ s, f i ∈ regAt z) : ratEval z (∏ i ∈ s, f i) = ∏ i ∈ s, ratEval z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratEval_one]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ regAt z := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ratEval_mul (hf a (Finset.mem_insert_self a s)) (Subring.prod_mem _ hs), ih hs]

/-- A function with non-zero value at `z` is regular at `z` (the junk value at a pole is `0`). -/
theorem mem_regAt_of_ratEval_ne_zero {z : ℂ} {f : RatFunc ℚ} (h : ratEval z f ≠ 0) :
    f ∈ regAt z :=
  RatFunc.eval₂_denom_ne_zero h

/-- A function with non-zero value at `z` is a unit of `regAt z`: its inverse is regular. -/
theorem inv_mem_regAt {z : ℂ} {f : RatFunc ℚ} (h : ratEval z f ≠ 0) : f⁻¹ ∈ regAt z := by
  intro h0
  apply h
  have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
    (RatFunc.denom_inv_dvd f) h0
  rw [ratEval, RatFunc.eval, this, zero_div]

/-- The value of the inverse of a function with non-zero value. -/
theorem ratEval_inv {z : ℂ} {f : RatFunc ℚ} (h : ratEval z f ≠ 0) :
    ratEval z f⁻¹ = (ratEval z f)⁻¹ := by
  have hf := mem_regAt_of_ratEval_ne_zero h
  have hinv := inv_mem_regAt h
  have h0 : f ≠ 0 := by
    rintro rfl
    exact h (ratEval_zero z)
  have h1 : ratEval z (f * f⁻¹) = 1 := by rw [mul_inv_cancel₀ h0, ratEval_one]
  rw [ratEval_mul hf hinv] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- Quotients of regular functions by functions with non-zero value are regular. -/
theorem div_mem_regAt_of_ne_zero {z : ℂ} {f g : RatFunc ℚ} (hf : f ∈ regAt z)
    (h : ratEval z g ≠ 0) : f / g ∈ regAt z := by
  rw [div_eq_mul_inv]
  exact Subring.mul_mem _ hf (inv_mem_regAt h)

/-- The value of a quotient of a regular function by a function with non-zero value. -/
theorem ratEval_div {z : ℂ} {f g : RatFunc ℚ} (hf : f ∈ regAt z) (h : ratEval z g ≠ 0) :
    ratEval z (f / g) = ratEval z f / ratEval z g := by
  rw [div_eq_mul_inv, ratEval_mul hf (inv_mem_regAt h), ratEval_inv h, div_eq_mul_inv]

/-- Cancelling a unit: if `g` has non-zero value at `z` and `g * f` is regular, then `f` is
regular. -/
theorem mem_regAt_of_mul_mem {z : ℂ} {f g : RatFunc ℚ} (hgz : ratEval z g ≠ 0)
    (h : g * f ∈ regAt z) : f ∈ regAt z := by
  have h0 : g ≠ 0 := by
    rintro rfl
    exact hgz (ratEval_zero z)
  have : f = g⁻¹ * (g * f) := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rw [this]
  exact Subring.mul_mem _ (inv_mem_regAt hgz) h

/-- `1 - q^m` is regular everywhere. -/
theorem one_sub_X_pow_mem_regAt (z : ℂ) (m : ℕ) :
    (1 - RatFunc.X ^ m : RatFunc ℚ) ∈ regAt z :=
  Subring.sub_mem _ (Subring.one_mem _) (Subring.pow_mem _ (X_mem_regAt z) m)

/-- The value of `1 - q^m` at `z` is `1 - z^m`. -/
theorem ratEval_one_sub_X_pow (z : ℂ) (m : ℕ) :
    ratEval z (1 - RatFunc.X ^ m) = 1 - z ^ m := by
  rw [ratEval_sub (Subring.one_mem _) (Subring.pow_mem _ (X_mem_regAt z) m), ratEval_one,
    ratEval_pow (X_mem_regAt z), ratEval_X]

/-- At a primitive `r`-th root of unity `ζ`, the function `1 - q^m` does not vanish when
`r ∤ m`. -/
theorem ratEval_one_sub_X_pow_ne_zero {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {m : ℕ}
    (hm : ¬ r ∣ m) : ratEval ζ (1 - RatFunc.X ^ m) ≠ 0 := by
  rw [ratEval_one_sub_X_pow]
  intro h
  exact hm ((hζ.pow_eq_one_iff_dvd m).mp (sub_eq_zero.mp h).symm)

/-- At a primitive `r`-th root of unity `ζ`, the function `1 - q^r` vanishes. -/
theorem ratEval_one_sub_X_pow_self {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) :
    ratEval ζ (1 - RatFunc.X ^ r) = 0 := by
  rw [ratEval_one_sub_X_pow, hζ.pow_eq_one, sub_self]

/-- At a primitive `r`-th root of unity `ζ`, `1 - q^m` is a unit of `regAt ζ` when `r ∤ m`:
it can be cancelled. -/
theorem mem_regAt_of_one_sub_X_pow_mul_mem {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {m : ℕ}
    (hm : ¬ r ∣ m) {f : RatFunc ℚ} (h : (1 - RatFunc.X ^ m) * f ∈ regAt ζ) : f ∈ regAt ζ :=
  mem_regAt_of_mul_mem (ratEval_one_sub_X_pow_ne_zero hζ hm) h

/-- A function with a non-zero "residue" `((1 - q^r) f)(ζ)` at a primitive `r`-th root of unity
`ζ` is not regular at `ζ`. -/
theorem notMem_regAt_of_residue_ne_zero {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    {f : RatFunc ℚ} (h : ratEval ζ ((1 - RatFunc.X ^ r) * f) ≠ 0) : f ∉ regAt ζ := by
  intro hf
  apply h
  rw [ratEval_mul (one_sub_X_pow_mem_regAt ζ r) hf, ratEval_one_sub_X_pow_self hζ, zero_mul]

/-- `1 - q^r` has a simple zero at a primitive `r`-th root of unity `ζ` (`0 < r`): every
function regular at `ζ` that vanishes at `ζ` is `1 - q^r` times a function regular at `ζ`. -/
theorem exists_eq_one_sub_X_pow_mul {ζ : ℂ} {r : ℕ} (hr : 0 < r) (hζ : IsPrimitiveRoot ζ r)
    {f : RatFunc ℚ} (hf : f ∈ regAt ζ) (h : ratEval ζ f = 0) :
    ∃ g ∈ regAt ζ, f = (1 - RatFunc.X ^ r) * g := by
  have hPζ : Polynomial.aeval ζ (Polynomial.X ^ r - 1 : ℚ[X]) = 0 := by
    simp [hζ.pow_eq_one]
  obtain ⟨Ψ, hΨ⟩ := minpoly.dvd ℚ ζ hPζ
  have hΨζ : Polynomial.aeval ζ Ψ ≠ 0 := by
    intro h0
    have hd := congrArg (fun p : ℚ[X] ↦ Polynomial.aeval ζ (Polynomial.derivative p)) hΨ
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero, map_add, map_mul, h0, minpoly.aeval, mul_zero,
      zero_mul, add_zero] at hd
    simp only [map_natCast, map_pow, Polynomial.aeval_X] at hd
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') (pow_ne_zero _ (hζ.ne_zero hr.ne')) hd
  have hden : Polynomial.aeval ζ f.denom ≠ 0 := mem_regAt_iff.mp hf
  have hnum : Polynomial.aeval ζ f.num = 0 := by
    rw [ratEval, RatFunc.eval, div_eq_zero_iff] at h
    exact h.resolve_right hden
  obtain ⟨s, hs⟩ := minpoly.dvd ℚ ζ hnum
  refine ⟨algebraMap ℚ[X] (RatFunc ℚ) s / algebraMap ℚ[X] (RatFunc ℚ) (-(f.denom * Ψ)),
    div_mem_regAt _ _ ?_, ?_⟩
  · rw [map_neg, map_mul, neg_ne_zero]
    exact mul_ne_zero hden hΨζ
  · have hΦ0 : algebraMap ℚ[X] (RatFunc ℚ) (minpoly ℚ ζ) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (minpoly.ne_zero (hζ.isIntegral hr).tower_top)
    have hd0 : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero f.denom_ne_zero
    have hΨ0 : algebraMap ℚ[X] (RatFunc ℚ) Ψ ≠ 0 := by
      refine RatFunc.algebraMap_ne_zero ?_
      rintro rfl
      exact hΨζ (map_zero _)
    have h1 : (1 - RatFunc.X ^ r : RatFunc ℚ) =
        -(algebraMap ℚ[X] (RatFunc ℚ) (minpoly ℚ ζ) * algebraMap ℚ[X] (RatFunc ℚ) Ψ) := by
      rw [← map_mul, ← hΨ, map_sub, map_pow, RatFunc.algebraMap_X, map_one, neg_sub]
    conv_lhs => rw [← RatFunc.num_div_denom f, hs]
    rw [h1, map_mul, map_neg, map_mul]
    field_simp

/-- For `0 < j`, `1 - q^(r j)` is `1 - q^r` times a unit of `regAt ζ` (the value of the
cofactor at `ζ` is `j`): a pole cancelled by `1 - q^(r j)` is cancelled by `1 - q^r`. -/
theorem one_sub_X_pow_mul_mem_regAt_of_mul {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {j : ℕ}
    (hj : 0 < j) {f : RatFunc ℚ} (h : (1 - RatFunc.X ^ (r * j)) * f ∈ regAt ζ) :
    (1 - RatFunc.X ^ r) * f ∈ regAt ζ := by
  have hXr : (RatFunc.X ^ r : RatFunc ℚ) ∈ regAt ζ := Subring.pow_mem _ (X_mem_regAt ζ) r
  have hgz : ratEval ζ (∑ i ∈ Finset.range j, (RatFunc.X ^ r) ^ i) ≠ 0 := by
    rw [ratEval_sum _ _ fun i _ ↦ Subring.pow_mem _ hXr i]
    simp only [ratEval_pow hXr, ratEval_pow (X_mem_regAt ζ), ratEval_X, hζ.pow_eq_one, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast hj.ne'
  refine mem_regAt_of_mul_mem hgz ?_
  rw [← mul_assoc, mul_comm (∑ i ∈ Finset.range j, _), mul_neg_geom_sum, ← pow_mul]
  exact h

/-! ### Series with regular coefficients -/

section Series

variable {σ : Type*}

/-- The coefficients of total degree `< k` of the series `f` are regular at `z`. -/
def seriesRegBelow (z : ℂ) (k : ℕ) (f : MvPowerSeries σ (RatFunc ℚ)) : Prop :=
  ∀ μ : σ →₀ ℕ, μ.degree < k → MvPowerSeries.coeff μ f ∈ regAt z

/-- All coefficients of the series `f` are regular at `z`. -/
def seriesRegAt (z : ℂ) (f : MvPowerSeries σ (RatFunc ℚ)) : Prop :=
  ∀ μ : σ →₀ ℕ, MvPowerSeries.coeff μ f ∈ regAt z

/-- A series is regular iff it is regular below every degree. -/
theorem seriesRegAt_iff_forall_seriesRegBelow {z : ℂ} {f : MvPowerSeries σ (RatFunc ℚ)} :
    seriesRegAt z f ↔ ∀ k, seriesRegBelow z k f :=
  ⟨fun h _ μ _ ↦ h μ, fun h μ ↦ h (μ.degree + 1) μ (Nat.lt_succ_self _)⟩

/-- Regularity below a degree is monotone in the degree. -/
theorem seriesRegBelow_mono {z : ℂ} {k l : ℕ} (hkl : k ≤ l)
    {f : MvPowerSeries σ (RatFunc ℚ)} (h : seriesRegBelow z l f) : seriesRegBelow z k f :=
  fun μ hμ ↦ h μ (lt_of_lt_of_le hμ hkl)

/-- Sums of series regular below degree `k`. -/
theorem seriesRegBelow_add {z : ℂ} {k : ℕ} {f g : MvPowerSeries σ (RatFunc ℚ)}
    (hf : seriesRegBelow z k f) (hg : seriesRegBelow z k g) : seriesRegBelow z k (f + g) := by
  intro μ hμ
  rw [map_add]
  exact Subring.add_mem _ (hf μ hμ) (hg μ hμ)

/-- Negatives of series regular below degree `k`. -/
theorem seriesRegBelow_neg {z : ℂ} {k : ℕ} {f : MvPowerSeries σ (RatFunc ℚ)}
    (hf : seriesRegBelow z k f) : seriesRegBelow z k (-f) := by
  intro μ hμ
  rw [map_neg]
  exact Subring.neg_mem _ (hf μ hμ)

/-- Differences of series regular below degree `k`. -/
theorem seriesRegBelow_sub {z : ℂ} {k : ℕ} {f g : MvPowerSeries σ (RatFunc ℚ)}
    (hf : seriesRegBelow z k f) (hg : seriesRegBelow z k g) : seriesRegBelow z k (f - g) := by
  intro μ hμ
  rw [map_sub]
  exact Subring.sub_mem _ (hf μ hμ) (hg μ hμ)

/-- Products of series regular below degree `k`. -/
theorem seriesRegBelow_mul {z : ℂ} {k : ℕ} {f g : MvPowerSeries σ (RatFunc ℚ)}
    (hf : seriesRegBelow z k f) (hg : seriesRegBelow z k g) : seriesRegBelow z k (f * g) := by
  classical
  intro μ hμ
  rw [MvPowerSeries.coeff_mul]
  refine Subring.sum_mem _ fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hp, map_add]
  exact Subring.mul_mem _ (hf p.1 (by omega)) (hg p.2 (by omega))

/-- Finite sums of series regular below degree `k`. -/
theorem seriesRegBelow_sum {z : ℂ} {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ (RatFunc ℚ)) (hf : ∀ i ∈ s, seriesRegBelow z k (f i)) :
    seriesRegBelow z k (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [map_sum]
  exact Subring.sum_mem _ fun i hi ↦ hf i hi μ hμ

/-- The constant series of a regular function is regular. -/
theorem seriesRegBelow_C {z : ℂ} (k : ℕ) {c : RatFunc ℚ} (hc : c ∈ regAt z) :
    seriesRegBelow z k (MvPowerSeries.C c : MvPowerSeries σ (RatFunc ℚ)) := by
  classical
  intro μ _
  rw [MvPowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact Subring.zero_mem _

/-- The series `1` is regular. -/
theorem seriesRegBelow_one (z : ℂ) (k : ℕ) :
    seriesRegBelow z k (1 : MvPowerSeries σ (RatFunc ℚ)) :=
  seriesRegBelow_C k (Subring.one_mem _)

/-- A variable is regular. -/
theorem seriesRegBelow_X (z : ℂ) (k : ℕ) (s : σ) :
    seriesRegBelow z k (MvPowerSeries.X s : MvPowerSeries σ (RatFunc ℚ)) := by
  classical
  intro μ _
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

/-- Finite products of series regular below degree `k`. -/
theorem seriesRegBelow_prod {z : ℂ} {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ (RatFunc ℚ)) (hf : ∀ i ∈ s, seriesRegBelow z k (f i)) :
    seriesRegBelow z k (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using seriesRegBelow_one z k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact seriesRegBelow_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The coefficient at `μ` of a product of two series without constant term only involves the
coefficients of the factors at exponents of degree `< |μ|`: if these are regular at `z`, so is
the coefficient of the product. -/
theorem coeff_mul_mem_regAt_of_constantCoeff_eq_zero {z : ℂ}
    {f g : MvPowerSeries σ (RatFunc ℚ)} (hf0 : MvPowerSeries.constantCoeff f = 0)
    (hg0 : MvPowerSeries.constantCoeff g = 0) (μ : σ →₀ ℕ)
    (hf : seriesRegBelow z μ.degree f) (hg : seriesRegBelow z μ.degree g) :
    MvPowerSeries.coeff μ (f * g) ∈ regAt z := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Subring.sum_mem _ fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hp, map_add]
  by_cases h1 : p.1.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp h1, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hf0, zero_mul]
    exact Subring.zero_mem _
  by_cases h2 : p.2.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp h2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hg0, mul_zero]
    exact Subring.zero_mem _
  exact Subring.mul_mem _ (hf p.1 (by omega)) (hg p.2 (by omega))

/-- Rational constants are regular everywhere. -/
theorem algebraMap_rat_mem_regAt (z : ℂ) (c : ℚ) : algebraMap ℚ (RatFunc ℚ) c ∈ regAt z := by
  rw [show algebraMap ℚ (RatFunc ℚ) c = RatFunc.C c from
    congrArg (· c) (Subsingleton.elim (algebraMap ℚ (RatFunc ℚ)) RatFunc.C)]
  exact C_mem_regAt z c

/-- The formal logarithm agrees with the series up to regular terms, one degree beyond the
regular range: if `f = 1 + O(w)` has regular coefficients below degree `k`, then for every `μ`
of degree `≤ k` the difference `[w^μ] log f - [w^μ] f` is regular (it is a polynomial with
rational coefficients in the coefficients of `f` of degree `< |μ|`). -/
theorem coeff_log_sub_coeff_mem_regAt {z : ℂ} {k : ℕ} {f : MvPowerSeries σ (RatFunc ℚ)}
    (hf0 : MvPowerSeries.constantCoeff f = 1) (hf : seriesRegBelow z k f) (μ : σ →₀ ℕ)
    (hμ : μ.degree ≤ k) :
    MvPowerSeries.coeff μ ((PowerSeries.log ℚ).subst (f - 1)) - MvPowerSeries.coeff μ f ∈
      regAt z := by
  have hY0 : MvPowerSeries.constantCoeff (f - 1) = 0 := by rw [map_sub, hf0, map_one, sub_self]
  have hY : seriesRegBelow z k (f - 1) := seriesRegBelow_sub hf (seriesRegBelow_one z k)
  have hYpow : ∀ n, seriesRegBelow z k ((f - 1) ^ n) := by
    intro n
    induction n with
    | zero => simpa using seriesRegBelow_one z k
    | succ n ih =>
      rw [pow_succ]
      exact seriesRegBelow_mul ih hY
  have key : ∀ n, MvPowerSeries.coeff μ ((f - 1) ^ (n + 2)) ∈ regAt z := by
    intro n
    rw [pow_succ']
    exact coeff_mul_mem_regAt_of_constantCoeff_eq_zero hY0
      (by rw [map_pow, hY0, zero_pow (Nat.succ_ne_zero n)]) μ (seriesRegBelow_mono hμ hY)
      (seriesRegBelow_mono hμ (hYpow (n + 1)))
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hY0),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (μ.degree + 2)) ?_,
    Finset.sum_range_succ', Finset.sum_range_succ']
  · have h1 : PowerSeries.coeff (0 + 1) (PowerSeries.log ℚ) = 1 := by
      simp [PowerSeries.coeff_log]
    have h0 : PowerSeries.coeff 0 (PowerSeries.log ℚ) = 0 := by simp [PowerSeries.coeff_log]
    rw [h1, h0, one_smul, zero_smul, add_zero, zero_add, pow_one, map_sub,
      show ∀ a b c : RatFunc ℚ, a + (b - c) - b = a - c from fun a b c ↦ by ring]
    simp only [Algebra.smul_def]
    exact Subring.sub_mem _ (Subring.sum_mem _ fun n _ ↦
      Subring.mul_mem _ (algebraMap_rat_mem_regAt z _) (key n))
      (seriesRegBelow_one z (k + 1) μ (by omega))
  · intro d hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hd'
    apply hd
    dsimp only
    rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : μ.degree < d))
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d hY0)

end Series

end Ising3D
