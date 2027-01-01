import ExactKreiss.Base
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.LittleLp.Complete
import Mathlib.Analysis.Normed.Lp.LittleLp.Infty
import Mathlib.Analysis.Normed.Lp.LittleLp.Single
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential

/-!
# Section 5: One-Sided Weighted Shift on `ℓ²(ℕ)` and Finite-Shift Comparison

Proves:
1. `weightedShift b : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2` with
   `wShift b j = √(1 + b / (j + 1))`.
2. `norm_weightedShift_pow_le`: `‖weightedShift b ^ n‖ ≤ √(n + 1)`.
3. `weightedShift_isUnit_resolvent`: for all `‖z‖ > 1`, `z • 1 - weightedShift b` is invertible,
   with explicit coordinate formula for `(z • 1 - weightedShift b)⁻¹ x`.
4. `weightedShift_hasKreissBound`: for every `K > 1`, `HasKreissBound (weightedShift (bVal K)) K`,
   proved via diagonal unitary modulation, the exact ground-state sum-of-squares identity (11)
   on finitely supported sequences, and `ℓ²` density.
5. `finiteShift_hasKreissBound`: for any `0 ≤ b ≤ 1`, any `K' > 0` with
   `HasKreissBound (weightedShift b) K'`, any `N ≥ 1`, and any finite forward shift on
   `EuclideanSpace ℂ (Fin N)` with real weights `0 ≤ a_j ≤ wShift b j`,
   `HasKreissBound (finiteShift N a) K'`.
-/

noncomputable section

namespace ExactKreiss

open Real Complex Filter Topology Finset
open scoped ENNReal NNReal InnerProductSpace

/-- Standard complex Hilbert sequence space `ℓ²(ℕ)`. -/
abbrev Ell2 := lp (fun _ : ℕ => ℂ) 2

section Ell2Helpers

theorem ell2_summable_sq (x : Ell2) : Summable (fun j : ℕ => ‖x j‖ ^ 2) := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at h
  simpa using h

theorem ell2_norm_sq_eq (x : Ell2) : ‖x‖ ^ 2 = ∑' j : ℕ, ‖x j‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa using h

theorem memℓp_two_of_summable {f : ℕ → ℂ} (h : Summable (fun j : ℕ => ‖f j‖ ^ 2)) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa using h

/-- Construct an element of `Ell2` from a square-summable sequence `f : ℕ → ℂ`. -/
def mkEll2 (f : ℕ → ℂ) (hf : Summable (fun j : ℕ => ‖f j‖ ^ 2)) : Ell2 :=
  ⟨f, memℓp_two_of_summable hf⟩

@[simp] theorem mkEll2_apply (f : ℕ → ℂ) (hf : Summable (fun j : ℕ => ‖f j‖ ^ 2)) (j : ℕ) :
    mkEll2 f hf j = f j := rfl

/-- Truncation of `x : Ell2` to indices `< M`. -/
def truncEll2 (M : ℕ) (x : Ell2) : Ell2 :=
  mkEll2 (fun j => if j < M then x j else 0) (by
    refine summable_of_ne_finset_zero (s := Finset.range M) fun j hj => ?_
    rw [Finset.mem_range, not_lt] at hj
    simp [not_lt.mpr hj])

@[simp] theorem truncEll2_apply (M : ℕ) (x : Ell2) (j : ℕ) :
    truncEll2 M x j = if j < M then x j else 0 := rfl

/-- Truncations `truncEll2 M x` converge to `x` in `Ell2` as `M → ∞`. -/
theorem tendsto_truncEll2 (x : Ell2) :
    Tendsto (fun M : ℕ => truncEll2 M x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Summable (fun j : ℕ => ‖x j‖ ^ 2) := ell2_summable_sq x
  have htail : Tendsto (fun M : ℕ => (∑' j : ℕ, ‖x j‖ ^ 2) - ∑ j ∈ Finset.range M, ‖x j‖ ^ 2)
      atTop (𝓝 0) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have hsub : (∑' j : ℕ, ‖x j‖ ^ 2) - (∑' j : ℕ, ‖x j‖ ^ 2) = 0 := sub_self _
    rw [← hsub]
    exact tendsto_const_nhds.sub h1
  have hsq : Tendsto (fun M : ℕ => ‖truncEll2 M x - x‖ ^ 2) atTop (𝓝 0) := by
    refine htail.congr fun M => ?_
    rw [ell2_norm_sq_eq]
    have hsplit : ∑' j : ℕ, ‖x j‖ ^ 2 =
        (∑ j ∈ Finset.range M, ‖x j‖ ^ 2) + ∑' j : ℕ, ‖(truncEll2 M x - x) j‖ ^ 2 := by
      have hterm : ∀ j : ℕ, ‖x j‖ ^ 2 =
          (if j < M then ‖x j‖ ^ 2 else 0) + ‖(truncEll2 M x - x) j‖ ^ 2 := by
        intro j
        change ‖x j‖ ^ 2 = (if j < M then ‖x j‖ ^ 2 else 0) + ‖truncEll2 M x j - x j‖ ^ 2
        rw [truncEll2_apply]
        split_ifs <;> simp
      have h1 : Summable (fun j : ℕ => if j < M then ‖x j‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := Finset.range M) fun j hj => by
          rw [Finset.mem_range, not_lt] at hj; simp [not_lt.mpr hj]
      have h2 : Summable (fun j : ℕ => ‖(truncEll2 M x - x) j‖ ^ 2) := ell2_summable_sq _
      rw [show (fun j : ℕ => ‖x j‖ ^ 2) = fun j =>
          (if j < M then ‖x j‖ ^ 2 else 0) + ‖(truncEll2 M x - x) j‖ ^ 2 from funext hterm,
        h1.tsum_add h2, tsum_eq_sum (s := Finset.range M) fun j hj => by
          rw [Finset.mem_range, not_lt] at hj; simp [not_lt.mpr hj]]
      congr 1
      refine Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    linarith
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun M => ?_
  dsimp [Function.comp_def]
  exact Real.sqrt_sq (norm_nonneg _)

/-- Diagonal unitary modulation `(modU θ x) j = exp (i * j * θ) * x j` on `Ell2`. -/
def modU (θ : ℝ) : Ell2 ≃ₗᵢ[ℂ] Ell2 :=
  { toFun := fun x =>
      mkEll2 (fun j => Complex.exp (((j : ℝ) * θ : ℝ) * Complex.I) * x j) (by
        have h := ell2_summable_sq x
        refine h.congr fun j => ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    invFun := fun x =>
      mkEll2 (fun j => Complex.exp (-(((j : ℝ) * θ : ℝ) * Complex.I)) * x j) (by
        have h := ell2_summable_sq x
        refine h.congr fun j => ?_
        rw [norm_mul,
          show -(((j : ℝ) * θ : ℝ) * Complex.I) = ((-((j : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
    map_add' := fun x y => by ext j; simp [mul_add]
    map_smul' := fun c x => by ext j; simp [mul_left_comm]
    left_inv := fun x => by
      ext j
      change Complex.exp (-(((j : ℝ) * θ : ℝ) * Complex.I)) *
          (Complex.exp (((j : ℝ) * θ : ℝ) * Complex.I) * x j) = x j
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    right_inv := fun x => by
      ext j
      change Complex.exp (((j : ℝ) * θ : ℝ) * Complex.I) *
          (Complex.exp (-(((j : ℝ) * θ : ℝ) * Complex.I)) * x j) = x j
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    norm_map' := fun x => by
      have hf : Summable (fun j : ℕ => ‖Complex.exp (((j : ℝ) * θ : ℝ) * Complex.I) * x j‖ ^ 2) :=
        (ell2_summable_sq x).congr fun j => by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      change ‖mkEll2 (fun j : ℕ => Complex.exp (((j : ℝ) * θ : ℝ) * Complex.I) * x j) hf‖ = ‖x‖
      have hsq : ‖mkEll2 (fun j : ℕ => Complex.exp (((j : ℝ) * θ : ℝ) * Complex.I) * x j) hf‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [ell2_norm_sq_eq, ell2_norm_sq_eq]
        refine tsum_congr fun j => ?_
        rw [mkEll2_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      nlinarith [norm_nonneg x, norm_nonneg (mkEll2 (fun j : ℕ => Complex.exp (((j : ℝ) * θ : ℝ) * Complex.I) * x j) hf)] }

end Ell2Helpers

section WeightedShiftDef

/-- Shift weights `w_j = √(1 + b / (j + 1))` (0-indexed, matching `√(1 + b / j)` for 1-based `j ≥ 1`). -/
def wShift (b : ℝ) (j : ℕ) : ℝ := Real.sqrt (1 + b / ((j : ℝ) + 1))

theorem wShift_nonneg (b : ℝ) (j : ℕ) : 0 ≤ wShift b j := Real.sqrt_nonneg _

theorem wShift_sq {b : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    wShift b j ^ 2 = 1 + b / ((j : ℝ) + 1) :=
  Real.sq_sqrt (by positivity)

theorem wShift_pos {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : 0 < wShift b j :=
  Real.sqrt_pos.mpr (by positivity)

theorem one_le_wShift {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : 1 ≤ wShift b j := by
  have hsq : (1 : ℝ) ^ 2 ≤ wShift b j ^ 2 := by
    rw [one_pow, wShift_sq hb]; linarith [show 0 ≤ b / ((j : ℝ) + 1) by positivity]
  nlinarith [wShift_nonneg b j]

theorem wShift_le_sqrt_two {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (j : ℕ) :
    wShift b j ≤ Real.sqrt 2 := by
  unfold wShift
  apply Real.sqrt_le_sqrt
  have h1 : b / ((j : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
  linarith

private theorem wShift_sq_le_one_add_abs (b : ℝ) (j : ℕ) :
    wShift b j ^ 2 ≤ 1 + |b| := by
  unfold wShift
  by_cases hnn : 0 ≤ 1 + b / ((j : ℝ) + 1)
  · rw [Real.sq_sqrt hnn]
    have hdiv : b / ((j : ℝ) + 1) ≤ |b| := by
      calc
        b / ((j : ℝ) + 1) ≤ |b| / ((j : ℝ) + 1) :=
          div_le_div_of_nonneg_right (le_abs_self b) (by positivity)
        _ ≤ |b| / 1 := div_le_div_of_nonneg_left (abs_nonneg b) zero_lt_one
            (by linarith [Nat.cast_nonneg (α := ℝ) j])
        _ = |b| := div_one _
    linarith
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnn), zero_pow two_ne_zero]
    linarith [abs_nonneg b]

/-- One-sided weighted forward shift `S` on `Ell2`: `(S x) 0 = 0`, `(S x) (j + 1) = w_j * x j`. -/
def weightedShift (b : ℝ) : Ell2 →L[ℂ] Ell2 :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        mkEll2 (fun i => match i with | 0 => 0 | j + 1 => (wShift b j : ℂ) * x j) (by
          have hshift : Summable (fun j : ℕ => ‖(wShift b j : ℂ) * x j‖ ^ 2) :=
            ((ell2_summable_sq x).mul_left (1 + |b|)).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by
              rw [norm_mul, Complex.norm_of_nonneg (wShift_nonneg b j), mul_pow]
              exact mul_le_mul_of_nonneg_right (wShift_sq_le_one_add_abs b j) (sq_nonneg _)
          rw [← summable_nat_add_iff 1]
          exact hshift)
      map_add' := fun x y => by ext i; cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; cases i <;> simp [mul_left_comm] }
    (Real.sqrt (1 + |b|))
    (fun x => by
      have hf : Summable (fun i : ℕ =>
          ‖(match i with | 0 => (0 : ℂ) | j + 1 => (wShift b j : ℂ) * x j)‖ ^ 2) := by
        rw [← summable_nat_add_iff 1]
        exact ((ell2_summable_sq x).mul_left (1 + |b|)).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by
          rw [norm_mul, Complex.norm_of_nonneg (wShift_nonneg b j), mul_pow]
          exact mul_le_mul_of_nonneg_right (wShift_sq_le_one_add_abs b j) (sq_nonneg _)
      change ‖mkEll2 (fun i => match i with | 0 => 0 | j + 1 => (wShift b j : ℂ) * x j) hf‖ ≤
        Real.sqrt (1 + |b|) * ‖x‖
      have hsq : ‖mkEll2 (fun i => match i with | 0 => 0 | j + 1 => (wShift b j : ℂ) * x j) hf‖ ^ 2 ≤
          (Real.sqrt (1 + |b|) * ‖x‖) ^ 2 := by
        rw [ell2_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity), ell2_norm_sq_eq, ← tsum_mul_left]
        simp only [mkEll2_apply]
        rw [hf.tsum_eq_zero_add]
        simp only [norm_zero, zero_pow two_ne_zero, zero_add]
        refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff 1).mpr hf)
          ((ell2_summable_sq x).mul_left (1 + |b|))
        rw [norm_mul, Complex.norm_of_nonneg (wShift_nonneg b j), mul_pow]
        exact mul_le_mul_of_nonneg_right (wShift_sq_le_one_add_abs b j) (sq_nonneg _)
      nlinarith [norm_nonneg (mkEll2 (fun i => match i with | 0 => 0 | j + 1 => (wShift b j : ℂ) * x j) hf),
        mul_nonneg (Real.sqrt_nonneg (1 + |b|)) (norm_nonneg x)])

@[simp] theorem weightedShift_apply_zero (b : ℝ) (x : Ell2) :
    weightedShift b x 0 = 0 := rfl

@[simp] theorem weightedShift_apply_succ (b : ℝ) (x : Ell2) (j : ℕ) :
    weightedShift b x (j + 1) = (wShift b j : ℂ) * x j := rfl

/-- Coordinate formula for powers of `weightedShift b`. -/
theorem weightedShift_pow_apply (b : ℝ) (n : ℕ) (x : Ell2) (i : ℕ) :
    ((weightedShift b ^ n) x) i =
      if n ≤ i then
        ((∏ k ∈ Finset.range n, wShift b (i - n + k) : ℝ) : ℂ) * x (i - n)
      else 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change (weightedShift b ((weightedShift b ^ n) x)) i = _
    cases i with
    | zero => simp
    | succ i =>
      rw [weightedShift_apply_succ, ih i]
      by_cases h : n ≤ i
      · have h' : n + 1 ≤ i + 1 := by omega
        simp only [h, h', ↓reduceIte]
        rw [show i + 1 - (n + 1) = i - n by omega,
          Finset.prod_range_succ, Complex.ofReal_mul, ← mul_assoc, mul_comm (wShift b i : ℂ),
          show i - n + n = i by omega]
      · have h' : ¬ (n + 1 ≤ i + 1) := by omega
        simp [h, h']

/-- Telescoping product bound: `∏_{k < n} wShift b (j + k)^2 ≤ n + 1` for `0 ≤ b ≤ 1`. -/
theorem prod_wShift_sq_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (j n : ℕ) :
    (∏ k ∈ Finset.range n, wShift b (j + k)) ^ 2 ≤ (n : ℝ) + 1 := by
  rw [← Finset.prod_pow]
  have htele : ∏ k ∈ Finset.range n, (((j + k : ℕ) : ℝ) + 2) / (((j + k : ℕ) : ℝ) + 1) =
      (((j + n : ℕ) : ℝ) + 1) / ((j : ℝ) + 1) := by
    induction n with
    | zero => simp [div_self (by positivity : ((j : ℝ) + 1) ≠ 0)]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (j : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
  have hle1 : ∏ k ∈ Finset.range n, wShift b (j + k) ^ 2 ≤
      ∏ k ∈ Finset.range n, (((j + k : ℕ) : ℝ) + 2) / (((j + k : ℕ) : ℝ) + 1) := by
    gcongr with k _
    rw [wShift_sq hb0]
    have hpos : (0 : ℝ) < ((j + k : ℕ) : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hpos]
    push_cast
    have hmul : (1 + b / ((j : ℝ) + (k : ℝ) + 1)) * ((j : ℝ) + (k : ℝ) + 1) =
        (j : ℝ) + (k : ℝ) + 1 + b := by field_simp [show (j : ℝ) + (k : ℝ) + 1 ≠ 0 by positivity]
    linarith
  rw [htele] at hle1
  refine hle1.trans ?_
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n]

/-- Shifting a `tsum` over `ℕ` when the first `n` terms vanish. -/
private theorem tsum_nat_shift_of_zero {f : ℕ → ℝ} (hf : Summable f) (n : ℕ)
    (h0 : ∀ i < n, f i = 0) :
    ∑' i : ℕ, f i = ∑' j : ℕ, f (j + n) := by
  induction n generalizing f with
  | zero => simp
  | succ k ih =>
    rw [hf.tsum_eq_zero_add, h0 0 (Nat.succ_pos k), zero_add]
    have hf' : Summable (fun j : ℕ => f (j + 1)) := (summable_nat_add_iff 1).mpr hf
    rw [ih hf' (fun i hi => h0 (i + 1) (by omega))]
    exact tsum_congr fun j => congrArg f (by omega)

/-- Power norm bound: `‖weightedShift b ^ n‖ ≤ √(n + 1)` for `0 ≤ b ≤ 1`. -/
theorem norm_weightedShift_pow_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (n : ℕ) :
    ‖weightedShift b ^ n‖ ≤ Real.sqrt ((n : ℝ) + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hsq : ‖(weightedShift b ^ n) x‖ ^ 2 ≤ (Real.sqrt ((n : ℝ) + 1) * ‖x‖) ^ 2 := by
    rw [ell2_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity), ell2_norm_sq_eq, ← tsum_mul_left]
    have hsum1 : Summable (fun i : ℕ => ‖((weightedShift b ^ n) x) i‖ ^ 2) := ell2_summable_sq _
    have hsum2 : Summable (fun j : ℕ => ((n : ℝ) + 1) * ‖x j‖ ^ 2) :=
      (ell2_summable_sq x).mul_left _
    rw [tsum_nat_shift_of_zero hsum1 n (fun i hi => by
      rw [weightedShift_pow_apply]; simp [not_le.mpr hi])]
    refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff n).mpr hsum1) hsum2
    rw [weightedShift_pow_apply]
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    rw [norm_mul, Complex.norm_of_nonneg (Finset.prod_nonneg fun _ _ => wShift_nonneg b _), mul_pow]
    exact mul_le_mul_of_nonneg_right (prod_wShift_sq_le hb0 hb1 j n) (sq_nonneg _)
  nlinarith [norm_nonneg ((weightedShift b ^ n) x), mul_nonneg (Real.sqrt_nonneg ((n : ℝ) + 1)) (norm_nonneg x)]

/-- Norm-convergent Neumann series resolvent of `weightedShift b` for `1 < ‖z‖`. -/
theorem weightedShift_isUnit_resolvent {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {z : ℂ} (hz : 1 < ‖z‖) :
    IsUnit (z • (1 : Ell2 →L[ℂ] Ell2) - weightedShift b) ∧
      ∀ (x : Ell2) (i : ℕ),
        (Ring.inverse (z • (1 : Ell2 →L[ℂ] Ell2) - weightedShift b) x) i =
          ∑ k ∈ Finset.range (i + 1),
            (z ^ (i - k + 1))⁻¹ *
              ((∏ m ∈ Finset.range (i - k), wShift b (k + m) : ℝ) : ℂ) * x k := by
  set S := weightedShift b
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  -- Summability of `‖(z^(n+1))⁻¹ • S^n‖` via `√(n+1) ≤ n + 1`
  let term : ℕ → (Ell2 →L[ℂ] Ell2) := fun n => (z ^ (n + 1))⁻¹ • S ^ n
  have hterm_norm : ∀ n : ℕ, ‖term n‖ ≤ ((n : ℝ) + 1) * (‖z‖⁻¹) ^ (n + 1) := by
    intro n
    dsimp [term]
    rw [norm_smul, norm_inv, norm_pow, ← inv_pow]
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), Real.sqrt_nonneg ((n : ℝ) + 1)]
    calc
      (‖z‖⁻¹) ^ (n + 1) * ‖S ^ n‖ ≤ (‖z‖⁻¹) ^ (n + 1) * Real.sqrt ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (norm_weightedShift_pow_le hb0 hb1 n) (by positivity)
      _ ≤ (‖z‖⁻¹) ^ (n + 1) * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = ((n : ℝ) + 1) * (‖z‖⁻¹) ^ (n + 1) := by ring
  have hsum_major : Summable (fun n : ℕ => ((n : ℝ) + 1) * (‖z‖⁻¹) ^ (n + 1)) := by
    set r : ℝ := ‖z‖⁻¹
    have hr_pos : 0 < r := inv_pos.mpr hz_pos
    have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ hz
    set q : ℝ := (1 + r) / 2
    have hq_nn : 0 ≤ q := by dsimp [q]; linarith
    have hq_lt1 : q < 1 := by dsimp [q]; linarith
    set u : ℝ := q / r
    have hu_gt1 : 1 < u := by dsimp [u, q]; rw [one_lt_div hr_pos]; linarith
    have hgeo : Summable (fun n : ℕ => (u - 1)⁻¹ * q ^ (n + 1)) :=
      (((summable_geometric_of_lt_one hq_nn hq_lt1).mul_right q).mul_left (u - 1)⁻¹).congr fun n => by
        rw [pow_succ]
    refine hgeo.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have hbern : 1 + ((n + 1 : ℕ) : ℝ) * (u - 1) ≤ u ^ (n + 1) := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ u - 1 by linarith) (n + 1)
      simpa using h
    have hlin : ((n : ℝ) + 1) ≤ (u - 1)⁻¹ * u ^ (n + 1) := by
      rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hu_gt1)]
      push_cast at hbern; linarith
    calc
      ((n : ℝ) + 1) * r ^ (n + 1) ≤ ((u - 1)⁻¹ * u ^ (n + 1)) * r ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hlin (by positivity)
      _ = (u - 1)⁻¹ * (u * r) ^ (n + 1) := by rw [mul_pow]; ring
      _ = (u - 1)⁻¹ * q ^ (n + 1) := by dsimp [u]; rw [div_mul_cancel₀ _ hr_pos.ne']
  have hterm_summable : Summable term :=
    Summable.of_norm_bounded hsum_major hterm_norm
  set R : Ell2 →L[ℂ] Ell2 := ∑' n : ℕ, term n
  -- Verify `(z • 1 - S) * R = 1` and `R * (z • 1 - S) = 1` by telescoping
  have hshift_eq : S * R = ∑' n : ℕ, z • term (n + 1) := by
    have h1 : S * R = ∑' n : ℕ, S * term n :=
      (ContinuousLinearMap.compL ℂ Ell2 Ell2 Ell2 S).map_tsum hterm_summable
    rw [h1]
    refine tsum_congr fun n => ?_
    dsimp [term]
    rw [mul_smul_comm, smul_smul, ← pow_succ']
    congr 1
    field_simp [hz0]; ring
  have hshift_eq2 : R * S = ∑' n : ℕ, z • term (n + 1) := by
    have h1 : R * S = ∑' n : ℕ, term n * S :=
      ((ContinuousLinearMap.compL ℂ Ell2 Ell2 Ell2).flip S).map_tsum hterm_summable
    rw [h1]
    refine tsum_congr fun n => ?_
    dsimp [term]
    rw [smul_mul_assoc, smul_smul, ← pow_succ]
    congr 1
    field_simp [hz0]; ring
  have hzR : z • R = 1 + ∑' n : ℕ, z • term (n + 1) := by
    have h1 : z • R = ∑' n : ℕ, z • term n :=
      (z • ContinuousLinearMap.id ℂ (Ell2 →L[ℂ] Ell2)).map_tsum hterm_summable
    have hsum_z : Summable (fun n : ℕ => z • term n) := hterm_summable.const_smul z
    rw [h1, hsum_z.tsum_eq_zero_add]
    congr 1
    dsimp [term]
    rw [pow_zero, pow_one, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  have hmul1 : (z • (1 : Ell2 →L[ℂ] Ell2) - S) * R = 1 := by
    rw [sub_mul, smul_mul_assoc, one_mul, hzR, hshift_eq, add_sub_cancel_right]
  have hmul2 : R * (z • (1 : Ell2 →L[ℂ] Ell2) - S) = 1 := by
    rw [mul_sub, mul_smul_comm, mul_one, hzR, hshift_eq2, add_sub_cancel_right]
  have hu : IsUnit (z • (1 : Ell2 →L[ℂ] Ell2) - S) := isUnit_iff_exists.mpr ⟨R, hmul1, hmul2⟩
  refine ⟨hu, fun x i => ?_⟩
  have hinv : Ring.inverse (z • (1 : Ell2 →L[ℂ] Ell2) - S) = R := by
    calc
      Ring.inverse (z • (1 : Ell2 →L[ℂ] Ell2) - S)
          = Ring.inverse (z • (1 : Ell2 →L[ℂ] Ell2) - S) * ((z • (1 : Ell2 →L[ℂ] Ell2) - S) * R) := by
            rw [hmul1, mul_one]
      _ = (Ring.inverse (z • (1 : Ell2 →L[ℂ] Ell2) - S) * (z • (1 : Ell2 →L[ℂ] Ell2) - S)) * R := by
            rw [mul_assoc]
      _ = R := by rw [Ring.inverse_mul_cancel _ hu, one_mul]
  rw [hinv]
  -- Evaluate `(R x) i` using continuity of `T ↦ (T x) i`
  let ev : (Ell2 →L[ℂ] Ell2) →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i).comp (ContinuousLinearMap.apply ℂ Ell2 x)
  have hev : (R x) i = ∑' n : ℕ, (term n x) i :=
    ev.map_tsum hterm_summable
  rw [hev, tsum_eq_sum (s := Finset.range (i + 1)) (fun n hn => by
    rw [Finset.mem_range, not_lt] at hn
    dsimp [term]
    change (z ^ (n + 1))⁻¹ * ((S ^ n) x) i = 0
    rw [weightedShift_pow_apply]; simp [not_le.mpr (Nat.lt_of_succ_le hn)])]
  -- Reindex `n ↦ k = i - n`
  have hbij : ∑ n ∈ Finset.range (i + 1), (term n x) i =
      ∑ k ∈ Finset.range (i + 1), (term (i - k) x) i := by
    refine Finset.sum_bij (fun n _ => i - n) (fun n hn => by rw [Finset.mem_range] at hn ⊢; omega)
      (fun n₁ hn₁ n₂ hn₂ h => by rw [Finset.mem_range] at hn₁ hn₂; omega)
      (fun k hk => ⟨i - k, by rw [Finset.mem_range] at hk ⊢; omega, by rw [Finset.mem_range] at hk; omega⟩)
      (fun n hn => by
        rw [Finset.mem_range] at hn
        have hsub : i - (i - n) = n := by omega
        rw [hsub])
  rw [hbij]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp [term]
  change (z ^ (i - k + 1))⁻¹ * ((S ^ (i - k)) x) i = _
  rw [weightedShift_pow_apply]
  simp only [Nat.sub_le, ↓reduceIte]
  rw [show i - (i - k) = k by omega, mul_assoc]

/-- Diagonal modulation conjugation: `modU θ * S * (modU θ)⁻¹ = exp (i θ) • S`. -/
theorem modU_conj_weightedShift (b θ : ℝ) (x : Ell2) :
    modU θ (weightedShift b ((modU θ).symm x)) =
      Complex.exp ((θ : ℂ) * Complex.I) • weightedShift b x := by
  ext i
  cases i with
  | zero => simp [modU]
  | succ j =>
    change Complex.exp ((((j + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) *
        ((wShift b j : ℂ) * (Complex.exp (-(((j : ℝ) * θ : ℝ) * Complex.I)) * x j)) =
      Complex.exp ((θ : ℂ) * Complex.I) * ((wShift b j : ℂ) * x j)
    have hexp : Complex.exp ((((j + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) *
        Complex.exp (-(((j : ℝ) * θ : ℝ) * Complex.I)) = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      Complex.exp ((((j + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) *
          ((wShift b j : ℂ) * (Complex.exp (-(((j : ℝ) * θ : ℝ) * Complex.I)) * x j))
          = (Complex.exp ((((j + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) *
              Complex.exp (-(((j : ℝ) * θ : ℝ) * Complex.I))) * ((wShift b j : ℂ) * x j) := by ring
      _ = Complex.exp ((θ : ℂ) * Complex.I) * ((wShift b j : ℂ) * x j) := by rw [hexp]

end WeightedShiftDef

section GroundStateKreiss

/-- Exact ground-state inequality (11) on finitely supported sequences for real `R = 1 + s` (`s > 0`):
`‖R • x - S x‖^2 ≥ (1 - d^2) s^2 ‖x‖^2`. -/
private theorem ground_state_finsupp {K s : ℝ} (hK1 : 1 < K) (hs : 0 < s)
    {M : ℕ} (x : Ell2) (hx : ∀ j ≥ M, x j = 0) :
    (1 - dVal K ^ 2) * s ^ 2 * ‖x‖ ^ 2 ≤
      ‖((1 + s : ℝ) : ℂ) • x - weightedShift (bVal K) x‖ ^ 2 := by
  set d := dVal K
  set b := bVal K
  set R : ℝ := 1 + s
  have hd_pos : 0 < d := dVal_pos hK1
  have hd_lt1 : d < 1 := dVal_lt_one hK1.le
  have hb_pos : 0 < b := bVal_pos hK1
  have hb_lt1 : b < 1 := bVal_lt_one hK1.le
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hbd : (2 - b) * d = b := two_sub_bVal_mul_d hK1.le
  -- Choose `0 < r < 1` with `r + r⁻¹ = 2 + d^2 s^2 / R`
  set c : ℝ := d ^ 2 * s ^ 2 / R
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set radC : ℝ := Real.sqrt (c * (4 + c))
  have hradC_sq : radC ^ 2 = c * (4 + c) := Real.sq_sqrt (by positivity)
  set r : ℝ := (2 + c - radC) / 2
  have hradC_lt : radC < 2 + c := by
    have hsq : radC ^ 2 < (2 + c) ^ 2 := by rw [hradC_sq]; nlinarith
    nlinarith [Real.sqrt_nonneg (c * (4 + c))]
  have hradC_gt : c < radC := by
    have hsq : c ^ 2 < radC ^ 2 := by rw [hradC_sq]; nlinarith
    nlinarith [Real.sqrt_nonneg (c * (4 + c))]
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hr_inv : r⁻¹ = (2 + c + radC) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [r]
    have : ((2 + c - radC) / 2) * ((2 + c + radC) / 2) = ((2 + c) ^ 2 - radC ^ 2) / 4 := by ring
    rw [this, hradC_sq]; ring
  have hr_sum : r + r⁻¹ = 2 + d ^ 2 * s ^ 2 / R := by
    rw [hr_inv]; dsimp [r, c]; ring
  have hr_diff : R * (r⁻¹ - r) = d * s * Real.sqrt (4 * R + d ^ 2 * s ^ 2) := by
    have hlhs : R * (r⁻¹ - r) = R * radC := by rw [hr_inv]; dsimp [r]; ring
    rw [hlhs]
    have hsq : (R * radC) ^ 2 = (d * s * Real.sqrt (4 * R + d ^ 2 * s ^ 2)) ^ 2 := by
      rw [mul_pow, hradC_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      dsimp [c]; field_simp [hR_pos.ne']
    nlinarith [mul_nonneg hR_pos.le (Real.sqrt_nonneg (c * (4 + c))),
      mul_nonneg (mul_nonneg hd_pos.le hs.le) (Real.sqrt_nonneg (4 * R + d ^ 2 * s ^ 2))]
  -- Define ground-state sequence `h j = (j + 1) * r^j / ∏_{k < j} wShift b k`
  let h : ℕ → ℝ := fun j => ((j : ℝ) + 1) * r ^ j / ∏ k ∈ Finset.range j, wShift b k
  have hh_pos : ∀ j : ℕ, 0 < h j := fun j =>
    div_pos (mul_pos (by positivity) (pow_pos hr_pos j))
      (Finset.prod_pos fun k _ => wShift_pos hb_pos.le k)
  have hfwd : ∀ j : ℕ, wShift b j * h (j + 1) / h j = r * (1 + 1 / ((j : ℝ) + 1)) := by
    intro j
    have hprod_pos : 0 < ∏ k ∈ Finset.range j, wShift b k :=
      Finset.prod_pos fun k _ => wShift_pos hb_pos.le k
    have hw_pos : 0 < wShift b j := wShift_pos hb_pos.le j
    dsimp [h]
    rw [Finset.prod_range_succ, pow_succ]
    push_cast
    field_simp [hprod_pos.ne', hw_pos.ne', (pow_pos hr_pos j).ne',
      show (j : ℝ) + 1 ≠ 0 by positivity]
  have hbwd : ∀ j : ℕ, wShift b j * h j / h (j + 1) = r⁻¹ * (1 - (1 - b) / ((j : ℝ) + 2)) := by
    intro j
    have hprod_pos : 0 < ∏ k ∈ Finset.range j, wShift b k :=
      Finset.prod_pos fun k _ => wShift_pos hb_pos.le k
    have hw_pos : 0 < wShift b j := wShift_pos hb_pos.le j
    have hw_sq : wShift b j ^ 2 = 1 + b / ((j : ℝ) + 1) := wShift_sq hb_pos.le j
    dsimp [h]
    rw [Finset.prod_range_succ, pow_succ]
    push_cast
    have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hprod_pos.ne', hw_pos.ne', (pow_pos hr_pos j).ne', hr_pos.ne', h1, h2]
    have hmul : ((j : ℝ) + 1) * wShift b j ^ 2 = (j : ℝ) + 1 + b := by
      rw [hw_sq]; field_simp [h1]
    nlinarith
  -- Diagonal nonnegative residual `diagTerm j ≥ 0`
  let diagTerm : ℕ → ℝ := fun j =>
    (2 * R + d ^ 2 * s ^ 2 + b / ((j : ℝ) + 1)) -
      R * (wShift b j * h (j + 1) / h j) -
      if j = 0 then 0 else R * (wShift b (j - 1) * h (j - 1) / h j)
  have hdiag_nn : ∀ j : ℕ, 0 ≤ diagTerm j := by
    intro j
    have hrad_ge : 2 + d ^ 2 * s ≤ Real.sqrt (4 * R + d ^ 2 * s ^ 2) := by
      have hsq : (2 + d ^ 2 * s) ^ 2 ≤ Real.sqrt (4 * R + d ^ 2 * s ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        dsimp [R]
        have hdiff : 4 * (1 + s) + d ^ 2 * s ^ 2 - (2 + d ^ 2 * s) ^ 2 =
            (1 - d ^ 2) * (4 * s + d ^ 2 * s ^ 2) := by ring
        have hnn : 0 ≤ (1 - d ^ 2) * (4 * s + d ^ 2 * s ^ 2) :=
          mul_nonneg (by nlinarith) (by positivity)
        linarith
      nlinarith [Real.sqrt_nonneg (4 * R + d ^ 2 * s ^ 2)]
    have hfull_eq : (2 * R + d ^ 2 * s ^ 2 + b / ((j : ℝ) + 1)) -
        R * (r * (1 + 1 / ((j : ℝ) + 1))) - R * (r⁻¹ * (1 - (1 - b) / ((j : ℝ) + 1))) =
        (b * s / (2 * ((j : ℝ) + 1))) * (Real.sqrt (4 * R + d ^ 2 * s ^ 2) - 2 - d ^ 2 * s) := by
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hRsum : R * (r + r⁻¹) = 2 * R + d ^ 2 * s ^ 2 := by
        rw [hr_sum]; field_simp [hR_pos.ne']
      have hnum : 2 * (b - R * (r - (1 - b) * r⁻¹)) =
          b * s * (Real.sqrt (4 * R + d ^ 2 * s ^ 2) - 2 - d ^ 2 * s) := by
        have halg : 2 * (b - R * (r - (1 - b) * r⁻¹)) =
            2 * b - b * (R * (r + r⁻¹)) + (2 - b) * (R * (r⁻¹ - r)) := by ring
        rw [halg, hRsum, hr_diff]
        dsimp [R]
        linear_combination (s * Real.sqrt (4 * (1 + s) + d ^ 2 * s ^ 2)) * hbd
      have hmain : (2 * R + d ^ 2 * s ^ 2 + b / ((j : ℝ) + 1)) -
          R * (r * (1 + 1 / ((j : ℝ) + 1))) - R * (r⁻¹ * (1 - (1 - b) / ((j : ℝ) + 1))) =
          (2 * R + d ^ 2 * s ^ 2 - R * (r + r⁻¹)) +
            (b - R * (r - (1 - b) * r⁻¹)) / ((j : ℝ) + 1) := by
        field_simp [hj1]; ring
      rw [hmain, hRsum, sub_self, zero_add]
      have hdiv : (b - R * (r - (1 - b) * r⁻¹)) / ((j : ℝ) + 1) =
          (2 * (b - R * (r - (1 - b) * r⁻¹))) / (2 * ((j : ℝ) + 1)) :=
        (mul_div_mul_left _ _ two_ne_zero).symm
      rw [hdiv, hnum]
      ring
    have hfull_nn : 0 ≤ (2 * R + d ^ 2 * s ^ 2 + b / ((j : ℝ) + 1)) -
        R * (r * (1 + 1 / ((j : ℝ) + 1))) - R * (r⁻¹ * (1 - (1 - b) / ((j : ℝ) + 1))) := by
      rw [hfull_eq]
      exact mul_nonneg (by positivity) (by linarith)
    dsimp [diagTerm]
    rw [hfwd j]
    cases j with
    | zero =>
      simp only [ite_true, sub_zero, Nat.cast_zero, zero_add] at hfull_nn ⊢
      have hdrop : 0 ≤ R * (r⁻¹ * (1 - (1 - b) / 1)) := by
        rw [div_one, show 1 - (1 - b) = b by ring]; positivity
      linarith
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hbwd k]
      have heq_cast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [heq_cast] at hfull_nn ⊢
      exact hfull_nn
  -- Express both `‖x‖^2` and `‖R • x - S x‖^2` as finite sums over `Finset.range (M + 1)`
  have hnorm_x : ‖x‖ ^ 2 = ∑ j ∈ Finset.range M, ‖x j‖ ^ 2 := by
    rw [ell2_norm_sq_eq, tsum_eq_sum (s := Finset.range M) fun j hj => by
      rw [Finset.mem_range, not_lt] at hj
      rw [hx j hj, norm_zero, zero_pow two_ne_zero]]
  have hnorm_Rx : ‖((1 + s : ℝ) : ℂ) • x - weightedShift b x‖ ^ 2 =
      ∑ j ∈ Finset.range (M + 1), ‖((1 + s : ℝ) : ℂ) * x j - weightedShift b x j‖ ^ 2 := by
    rw [ell2_norm_sq_eq, tsum_eq_sum (s := Finset.range (M + 1)) fun j hj => by
      rw [Finset.mem_range, not_lt] at hj
      cases j with
      | zero => omega
      | succ k =>
        change ‖((1 + s : ℝ) : ℂ) * x (k + 1) - (wShift b k : ℂ) * x k‖ ^ 2 = 0
        rw [hx (k + 1) (by omega), hx k (by omega), mul_zero, mul_zero, sub_self, norm_zero, zero_pow two_ne_zero]]
    rfl
  -- Exact telescoping identity: LHS - (1 - d^2) s^2 ‖x‖^2 = edge squares + diagonal residuals
  have htelesc :
      (∑ j ∈ Finset.range (M + 1), ‖(R : ℂ) * x j - weightedShift b x j‖ ^ 2) -
        (1 - d ^ 2) * s ^ 2 * (∑ j ∈ Finset.range M, ‖x j‖ ^ 2) =
      (∑ j ∈ Finset.range M, R * wShift b j * h j * h (j + 1) *
        ‖x j / (h j : ℂ) - x (j + 1) / (h (j + 1) : ℂ)‖ ^ 2) +
      (∑ j ∈ Finset.range M, diagTerm j * ‖x j‖ ^ 2) := by
    -- Expand LHS
    have hlhs_exp : ∑ j ∈ Finset.range (M + 1), ‖(R : ℂ) * x j - weightedShift b x j‖ ^ 2 =
        (∑ j ∈ Finset.range M, (R ^ 2 + wShift b j ^ 2) * ‖x j‖ ^ 2) -
        (∑ j ∈ Finset.range M, 2 * R * wShift b j * (x (j + 1) * starRingEnd ℂ (x j)).re) := by
      have hterm : ∀ j : ℕ, ‖(R : ℂ) * x j - weightedShift b x j‖ ^ 2 =
          R ^ 2 * ‖x j‖ ^ 2 +
            (if j = 0 then 0 else wShift b (j - 1) ^ 2 * ‖x (j - 1)‖ ^ 2) -
            (if j = 0 then 0 else 2 * R * wShift b (j - 1) * (x j * starRingEnd ℂ (x (j - 1))).re) := by
        intro j
        cases j with
        | zero =>
          simp only [weightedShift_apply_zero, sub_zero, ite_true, add_zero,
            norm_mul, Complex.norm_of_nonneg hR_pos.le, mul_pow]
        | succ k =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, weightedShift_apply_succ]
          rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
            Complex.normSq_apply, Complex.normSq_apply]
          simp [Complex.mul_re, Complex.mul_im]
          ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hRsum : ∑ j ∈ Finset.range (M + 1), R ^ 2 * ‖x j‖ ^ 2 =
          ∑ j ∈ Finset.range M, R ^ 2 * ‖x j‖ ^ 2 := by
        rw [Finset.sum_range_succ, hx M le_rfl, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      have hwsum : ∑ j ∈ Finset.range (M + 1), (if j = 0 then 0 else wShift b (j - 1) ^ 2 * ‖x (j - 1)‖ ^ 2) =
          ∑ j ∈ Finset.range M, wShift b j ^ 2 * ‖x j‖ ^ 2 := by
        rw [Finset.sum_range_succ']; simp
      have hcross : ∑ j ∈ Finset.range (M + 1),
          (if j = 0 then 0 else 2 * R * wShift b (j - 1) * (x j * starRingEnd ℂ (x (j - 1))).re) =
          ∑ j ∈ Finset.range M, 2 * R * wShift b j * (x (j + 1) * starRingEnd ℂ (x j)).re := by
        rw [Finset.sum_range_succ']; simp
      rw [hRsum, hwsum, hcross, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    -- Expand edge squares on RHS
    have hedge_exp : ∑ j ∈ Finset.range M, R * wShift b j * h j * h (j + 1) *
          ‖x j / (h j : ℂ) - x (j + 1) / (h (j + 1) : ℂ)‖ ^ 2 =
        (∑ j ∈ Finset.range M, R * (wShift b j * h (j + 1) / h j) * ‖x j‖ ^ 2) +
        (∑ j ∈ Finset.range M, (if j = 0 then 0 else R * (wShift b (j - 1) * h (j - 1) / h j) * ‖x j‖ ^ 2)) -
        (∑ j ∈ Finset.range M, 2 * R * wShift b j * (x (j + 1) * starRingEnd ℂ (x j)).re) := by
      have hterm : ∀ j : ℕ, R * wShift b j * h j * h (j + 1) *
            ‖x j / (h j : ℂ) - x (j + 1) / (h (j + 1) : ℂ)‖ ^ 2 =
          R * (wShift b j * h (j + 1) / h j) * ‖x j‖ ^ 2 +
          R * (wShift b j * h j / h (j + 1)) * ‖x (j + 1)‖ ^ 2 -
          2 * R * wShift b j * (x (j + 1) * starRingEnd ℂ (x j)).re := by
        intro j
        have hj0 : h j ≠ 0 := (hh_pos j).ne'
        have hj1 : h (j + 1) ≠ 0 := (hh_pos (j + 1)).ne'
        have hsq_exp : ‖x j / (h j : ℂ) - x (j + 1) / (h (j + 1) : ℂ)‖ ^ 2 =
            ‖x j‖ ^ 2 / h j ^ 2 + ‖x (j + 1)‖ ^ 2 / h (j + 1) ^ 2 -
              2 * (x (j + 1) * starRingEnd ℂ (x j)).re / (h j * h (j + 1)) := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
            Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
            Complex.mul_re, Complex.conj_re, Complex.conj_im]
          field_simp [hj0, hj1]
          ring
        rw [hsq_exp]
        field_simp [hj0, hj1]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 2
      -- Shift `∑_{j < M} R * (w_j h_j / h_{j+1}) * ‖x (j + 1)‖^2` using `x M = 0`
      cases M with
      | zero => simp
      | succ M' =>
        rw [Finset.sum_range_succ, hx (M' + 1) le_rfl, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        conv_rhs => rw [Finset.sum_range_succ']
        simp
    rw [hlhs_exp, hedge_exp, Finset.mul_sum]
    have hcombine :
        (∑ j ∈ Finset.range M, (R ^ 2 + wShift b j ^ 2) * ‖x j‖ ^ 2) -
          (∑ j ∈ Finset.range M, (1 - d ^ 2) * s ^ 2 * ‖x j‖ ^ 2) =
        (∑ j ∈ Finset.range M, R * (wShift b j * h (j + 1) / h j) * ‖x j‖ ^ 2) +
        (∑ j ∈ Finset.range M, (if j = 0 then 0 else R * (wShift b (j - 1) * h (j - 1) / h j) * ‖x j‖ ^ 2)) +
        (∑ j ∈ Finset.range M, diagTerm j * ‖x j‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdiag_rw : R ^ 2 + wShift b j ^ 2 - (1 - d ^ 2) * s ^ 2 =
          2 * R + d ^ 2 * s ^ 2 + b / ((j : ℝ) + 1) := by
        rw [wShift_sq hb_pos.le j]; dsimp [R]; ring
      dsimp [diagTerm]
      split_ifs <;> nlinarith
    linarith
  rw [hnorm_x, hnorm_Rx]
  have hrhs_nn : 0 ≤ (∑ j ∈ Finset.range M, R * wShift b j * h j * h (j + 1) *
      ‖x j / (h j : ℂ) - x (j + 1) / (h (j + 1) : ℂ)‖ ^ 2) +
      (∑ j ∈ Finset.range M, diagTerm j * ‖x j‖ ^ 2) := by
    refine add_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun j _ => ?_
      have := hh_pos j; have := hh_pos (j + 1); have := wShift_nonneg b j
      positivity
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (hdiag_nn j) (sq_nonneg _)
  linarith

/-- **Section 5 Main Theorem:**
For every `K > 1`, the infinite one-sided weighted shift `weightedShift (bVal K)` on `ℓ²(ℕ)`
satisfies `HasKreissBound (weightedShift (bVal K)) K`. -/
theorem weightedShift_hasKreissBound {K : ℝ} (hK1 : 1 < K) :
    HasKreissBound (weightedShift (bVal K)) K := by
  have hb0 : 0 ≤ bVal K := (bVal_pos hK1).le
  have hb1 : bVal K ≤ 1 := (bVal_lt_one hK1.le).le
  have hK0 : 0 < K := by linarith
  have h1md : 1 - dVal K ^ 2 = (K ^ 2)⁻¹ := one_sub_dVal_sq hK1.le
  set S := weightedShift (bVal K)
  intro z hz
  obtain ⟨hu, _⟩ := weightedShift_isUnit_resolvent hb0 hb1 hz
  refine ⟨hu, ?_⟩
  set s : ℝ := ‖z‖ - 1
  have hs : 0 < s := sub_pos.mpr hz
  have hz_polar : z = ((1 + s : ℝ) : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    have h1ps : 1 + s = ‖z‖ := by dsimp [s]; ring
    rw [h1ps]; exact this.symm
  -- Step 1: Lower bound `‖(1 + s) • u - S u‖ ≥ (s / K) * ‖u‖` for all `u : Ell2` by density
  have hreal_lower : ∀ u : Ell2, (s / K) * ‖u‖ ≤ ‖((1 + s : ℝ) : ℂ) • u - S u‖ := by
    intro u
    have hseq : ∀ M : ℕ, (1 - dVal K ^ 2) * s ^ 2 * ‖truncEll2 M u‖ ^ 2 ≤
        ‖((1 + s : ℝ) : ℂ) • truncEll2 M u - S (truncEll2 M u)‖ ^ 2 := fun M =>
      ground_state_finsupp hK1 hs (M := M) (truncEll2 M u) (fun j hj => by
        rw [truncEll2_apply]; simp [not_lt.mpr hj])
    have hcont_lhs : Continuous (fun v : Ell2 => (1 - dVal K ^ 2) * s ^ 2 * ‖v‖ ^ 2) :=
      continuous_const.mul (continuous_norm.pow 2)
    have hcont_rhs : Continuous (fun v : Ell2 => ‖((1 + s : ℝ) : ℂ) • v - S v‖ ^ 2) :=
      ((((((1 + s : ℝ) : ℂ) • (1 : Ell2 →L[ℂ] Ell2) - S).continuous).norm).pow 2)
    have hlim := le_of_tendsto_of_tendsto
      ((hcont_lhs.tendsto u).comp (tendsto_truncEll2 u))
      ((hcont_rhs.tendsto u).comp (tendsto_truncEll2 u))
      (Eventually.of_forall hseq)
    rw [h1md] at hlim
    have hsq : ((s / K) * ‖u‖) ^ 2 ≤ ‖((1 + s : ℝ) : ℂ) • u - S u‖ ^ 2 := by
      have : ((s / K) * ‖u‖) ^ 2 = (K ^ 2)⁻¹ * s ^ 2 * ‖u‖ ^ 2 := by field_simp [hK0.ne']
      linarith
    nlinarith [norm_nonneg (((1 + s : ℝ) : ℂ) • u - S u), mul_nonneg (div_nonneg hs.le hK0.le) (norm_nonneg u)]
  -- Step 2: Rotate `z` to real `1 + s` via `modU z.arg`
  have hz_lower : ∀ y : Ell2, (s / K) * ‖y‖ ≤ ‖z • y - S y‖ := by
    intro y
    set θ := z.arg
    set u : Ell2 := modU θ y
    have hu_norm : ‖u‖ = ‖y‖ := (modU θ).norm_map y
    have hrot : modU θ (z • y - S y) =
        Complex.exp ((θ : ℂ) * Complex.I) • (((1 + s : ℝ) : ℂ) • u - S u) := by
      have hSu : modU θ (S y) = Complex.exp ((θ : ℂ) * Complex.I) • S u := by
        have h := modU_conj_weightedShift (bVal K) θ u
        simpa [u, S] using h
      rw [map_sub, map_smul, hSu, hz_polar, smul_sub, smul_smul, mul_comm ((1 + s : ℝ) : ℂ)]
    have hnorm_eq : ‖z • y - S y‖ = ‖((1 + s : ℝ) : ℂ) • u - S u‖ := by
      calc
        ‖z • y - S y‖ = ‖modU θ (z • y - S y)‖ := ((modU θ).norm_map _).symm
        _ = ‖Complex.exp ((θ : ℂ) * Complex.I) • (((1 + s : ℝ) : ℂ) • u - S u)‖ := by rw [hrot]
        _ = ‖((1 + s : ℝ) : ℂ) • u - S u‖ := by
            rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hnorm_eq, ← hu_norm]
    exact hreal_lower u
  -- Step 3: Conclude `s * ‖(z • 1 - S)⁻¹‖ ≤ K`
  have hinv_le : ‖Ring.inverse (z • (1 : Ell2 →L[ℂ] Ell2) - S)‖ ≤ K / s := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    set y := Ring.inverse (z • (1 : Ell2 →L[ℂ] Ell2) - S) x
    have hxy : z • y - S y = x := by
      have hm := Ring.mul_inverse_cancel _ hu
      have happ := congrArg (fun T : Ell2 →L[ℂ] Ell2 => T x) hm
      exact happ
    have h1 := hz_lower y
    rw [hxy] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0] at h1
    linarith
  have hres : s * ‖Ring.inverse (z • (1 : Ell2 →L[ℂ] Ell2) - S)‖ ≤ K := by
    calc
      s * ‖Ring.inverse (z • (1 : Ell2 →L[ℂ] Ell2) - S)‖ ≤ s * (K / s) :=
        mul_le_mul_of_nonneg_left hinv_le hs.le
      _ = K := mul_div_cancel₀ K hs.ne'
  exact hres

end GroundStateKreiss

section FiniteShiftComparison

/-- Finite forward weighted shift on `EuclideanSpace ℂ (Fin N)` with real weights
`a : Fin (N - 1) → ℝ`: `(finiteShift N a x) 0 = 0`, `(finiteShift N a x) (j + 1) = a_j * x_j`. -/
def finiteShift (N : ℕ) (a : Fin (N - 1) → ℝ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        WithLp.toLp 2 (fun i : Fin N =>
          if h : 0 < i.val then
            (a ⟨i.val - 1, by omega⟩ : ℂ) * x.ofLp ⟨i.val - 1, by omega⟩
          else 0)
      map_add' := fun x y => by
        ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

theorem finiteShift_apply_zero (N : ℕ) (a : Fin (N - 1) → ℝ)
    (x : EuclideanSpace ℂ (Fin N)) (h0 : 0 < N) :
    (finiteShift N a x).ofLp ⟨0, h0⟩ = 0 := by
  simp [finiteShift]

theorem finiteShift_apply_succ (N : ℕ) (a : Fin (N - 1) → ℝ)
    (x : EuclideanSpace ℂ (Fin N)) (j : ℕ) (hj : j + 1 < N) :
    (finiteShift N a x).ofLp ⟨j + 1, hj⟩ =
      (a ⟨j, by omega⟩ : ℂ) * x.ofLp ⟨j, by omega⟩ := by
  simp [finiteShift]

/-- Coordinate formula for powers of `finiteShift N a`. -/
theorem finiteShift_pow_apply (N : ℕ) (a : Fin (N - 1) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    ((finiteShift N a ^ n) x).ofLp i =
      if h : n ≤ i.val then
        ((∏ m ∈ Finset.range n,
          if hm : i.val - n + m < N - 1 then a ⟨i.val - n + m, hm⟩ else 0 : ℝ) : ℂ) *
          x.ofLp ⟨i.val - n, by omega⟩
      else 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change (finiteShift N a ((finiteShift N a ^ n) x)).ofLp i = _
    by_cases hi0 : 0 < i.val
    · have hi_eq : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq, finiteShift_apply_succ, ih ⟨i.val - 1, by omega⟩]
      dsimp only
      by_cases h : n ≤ i.val - 1
      · have h' : n + 1 ≤ i.val - 1 + 1 := by omega
        simp only [h, h', ↓reduceDIte]
        have hsub : i.val - 1 + 1 - (n + 1) = i.val - 1 - n := by omega
        rw [Finset.prod_range_succ]
        simp only [show i.val - 1 + 1 - (n + 1) + n < N - 1 by omega, ↓reduceDIte]
        have heq_idx : (⟨i.val - 1 + 1 - (n + 1) + n, by omega⟩ : Fin (N - 1)) =
            ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq_idx, Complex.ofReal_mul, ← mul_assoc]
        congr 1
        · rw [mul_comm]
          congr 1; congr 1
          refine Finset.prod_congr rfl fun m _ => by simp [hsub]
        · exact congrArg x.ofLp (Fin.ext (by dsimp; omega))
      · have h' : ¬ (n + 1 ≤ i.val - 1 + 1) := by omega
        simp [h, h']
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq, finiteShift_apply_zero]
      simp

/-- Every finite forward shift is nilpotent of order `N`: `finiteShift N a ^ N = 0`. -/
theorem finiteShift_nilpotent (N : ℕ) (a : Fin (N - 1) → ℝ) :
    finiteShift N a ^ N = 0 := by
  apply ContinuousLinearMap.ext; intro x
  ext i
  rw [finiteShift_pow_apply]
  simp [not_le.mpr i.isLt]

/-- **Section 5 Finite-Shift Comparison Theorem:**
For any `0 ≤ b ≤ 1`, any `K' > 0` with `HasKreissBound (weightedShift b) K'`, any `N ≥ 1`,
and any real weights `0 ≤ a_j ≤ wShift b j`, the finite forward shift `finiteShift N a` on
`EuclideanSpace ℂ (Fin N)` satisfies `HasKreissBound (finiteShift N a) K'`. -/
theorem finiteShift_hasKreissBound {b K' : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hS : HasKreissBound (weightedShift b) K') {N : ℕ} (a : Fin (N - 1) → ℝ)
    (ha_nn : ∀ j : Fin (N - 1), 0 ≤ a j) (ha_le : ∀ j : Fin (N - 1), a j ≤ wShift b j.val) :
    HasKreissBound (finiteShift N a) K' := by
  set A := finiteShift N a
  have hAN : A ^ N = 0 := finiteShift_nilpotent N a
  intro z hz
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  -- Finite Neumann inverse `R = ∑_{m < N} z^{-(m+1)} • A^m`
  let R : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    ∑ m ∈ Finset.range N, (z ^ (m + 1))⁻¹ • A ^ m
  have hRapp : ∀ v, R v = ∑ m ∈ Finset.range N, (z ^ (m + 1))⁻¹ • (A ^ m) v := by
    intro v
    have hind : ∀ F : Finset ℕ, (∑ m ∈ F, (z ^ (m + 1))⁻¹ • A ^ m) v =
        ∑ m ∈ F, (z ^ (m + 1))⁻¹ • (A ^ m) v := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert k F hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        change ((z ^ (k + 1))⁻¹ • A ^ k) v + (∑ m ∈ F, (z ^ (m + 1))⁻¹ • A ^ m) v = _
        rw [ih]; rfl
    exact hind (Finset.range N)
  have hmul1 : (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - A) * R = 1 := by
    apply ContinuousLinearMap.ext; intro x
    change z • (R x) - A (R x) = x
    rw [hRapp x, Finset.smul_sum, map_sum]
    have h1 : ∑ m ∈ Finset.range N, z • ((z ^ (m + 1))⁻¹ • (A ^ m) x) =
        ∑ m ∈ Finset.range N, (z ^ m)⁻¹ • (A ^ m) x := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul, pow_succ, mul_inv, mul_comm (z ^ m)⁻¹, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
    have h2 : ∑ m ∈ Finset.range N, A ((z ^ (m + 1))⁻¹ • (A ^ m) x) =
        ∑ m ∈ Finset.range N, (z ^ (m + 1))⁻¹ • (A ^ (m + 1)) x := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [A.map_smul, pow_succ' A m]; rfl
    rw [h1, h2]
    cases N with
    | zero =>
      have : x = 0 := by ext i; exact Fin.elim0 i
      simp [this]
    | succ N' =>
      rw [Finset.sum_range_succ' (f := fun m => (z ^ m)⁻¹ • (A ^ m) x), pow_zero, inv_one, one_smul,
        pow_zero]
      change (∑ k ∈ Finset.range N', (z ^ (k + 1))⁻¹ • (A ^ (k + 1)) x) + x -
        ∑ m ∈ Finset.range (N' + 1), (z ^ (m + 1))⁻¹ • (A ^ (m + 1)) x = x
      rw [Finset.sum_range_succ (f := fun m => (z ^ (m + 1))⁻¹ • (A ^ (m + 1)) x)]
      have hANx : (A ^ (N' + 1)) x = 0 :=
        congrArg (fun T : EuclideanSpace ℂ (Fin (N' + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (N' + 1)) => T x) hAN
      rw [hANx, smul_zero, add_zero]
      abel
  have hmul2 : R * (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - A) = 1 := by
    apply ContinuousLinearMap.ext; intro x
    change R (z • x - A x) = x
    rw [hRapp]
    have hterm : ∀ m : ℕ, (z ^ (m + 1))⁻¹ • (A ^ m) (z • x - A x) =
        (z ^ m)⁻¹ • (A ^ m) x - (z ^ (m + 1))⁻¹ • (A ^ (m + 1)) x := by
      intro m
      rw [map_sub, map_smul, smul_sub, smul_smul]
      have hcoeff : (z ^ (m + 1))⁻¹ * z = (z ^ m)⁻¹ := by
        rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
      rw [hcoeff, pow_succ A m]
      rfl
    simp_rw [hterm, Finset.sum_sub_distrib]
    cases N with
    | zero =>
      have : x = 0 := by ext i; exact Fin.elim0 i
      simp [this]
    | succ N' =>
      rw [Finset.sum_range_succ' (f := fun m => (z ^ m)⁻¹ • (A ^ m) x), pow_zero, inv_one, one_smul,
        pow_zero]
      change (∑ k ∈ Finset.range N', (z ^ (k + 1))⁻¹ • (A ^ (k + 1)) x) + x -
        ∑ m ∈ Finset.range (N' + 1), (z ^ (m + 1))⁻¹ • (A ^ (m + 1)) x = x
      rw [Finset.sum_range_succ (f := fun m => (z ^ (m + 1))⁻¹ • (A ^ (m + 1)) x)]
      have hANx : (A ^ (N' + 1)) x = 0 :=
        congrArg (fun T : EuclideanSpace ℂ (Fin (N' + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (N' + 1)) => T x) hAN
      rw [hANx, smul_zero, add_zero]
      abel
  have hu : IsUnit (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - A) :=
    isUnit_iff_exists.mpr ⟨R, hmul1, hmul2⟩
  refine ⟨hu, ?_⟩
  have hinv : Ring.inverse (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - A) = R := by
    calc
      Ring.inverse (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - A)
          = Ring.inverse (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - A) *
              ((z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - A) * R) := by
            rw [hmul1, mul_one]
      _ = (Ring.inverse (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - A) *
              (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - A)) * R := by
            rw [mul_assoc]
      _ = R := by rw [Ring.inverse_mul_cancel _ hu, one_mul]
  rw [hinv]
  -- Entrywise dominance by `(|z| • 1 - weightedShift b)⁻¹` on zero-padded `|x|`
  have hR_le : ‖R‖ ≤ K' / (‖z‖ - 1) := by
    have hK'_nn : 0 ≤ K' := hS.nonneg
    refine ContinuousLinearMap.opNorm_le_bound R (by positivity) fun x => ?_
    let y : Ell2 := mkEll2 (fun k => if hk : k < N then ((‖x.ofLp ⟨k, hk⟩‖ : ℝ) : ℂ) else 0) (by
      refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      simp [not_lt.mpr hk])
    have hy_norm : ‖y‖ = ‖x‖ := by
      have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [ell2_norm_sq_eq, EuclideanSpace.norm_sq_eq,
          tsum_eq_sum (s := Finset.range N) fun k hk => by
            rw [Finset.mem_range, not_lt] at hk
            dsimp [y]; simp [not_lt.mpr hk]]
        rw [← Fin.sum_univ_eq_sum_range (fun k => ‖y k‖ ^ 2)]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [y]; simp [i.isLt]
      nlinarith [norm_nonneg y, norm_nonneg x]
    have hzn : 1 < ‖((‖z‖ : ℝ) : ℂ)‖ := by rwa [Complex.norm_of_nonneg hz_pos.le]
    obtain ⟨_, hS_coord⟩ := weightedShift_isUnit_resolvent hb0 hb1 hzn
    set RS_y : Ell2 := Ring.inverse (((‖z‖ : ℝ) : ℂ) • (1 : Ell2 →L[ℂ] Ell2) - weightedShift b) y
    have hcoord_le : ∀ i : Fin N, ‖(R x).ofLp i‖ ≤ ‖RS_y i.val‖ := by
      intro i
      -- Evaluate `(R x).ofLp i` explicitly
      have hRx_i : (R x).ofLp i =
          ∑ m ∈ Finset.range (i.val + 1),
            (z ^ (m + 1))⁻¹ *
              ((∏ j ∈ Finset.range m,
                if hj : i.val - m + j < N - 1 then a ⟨i.val - m + j, hj⟩ else 0 : ℝ) : ℂ) *
              x.ofLp ⟨i.val - m, by omega⟩ := by
        have hsum : (R x).ofLp i = ∑ m ∈ Finset.range N, (z ^ (m + 1))⁻¹ * ((A ^ m) x).ofLp i := by
          rw [hRapp x]
          simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hsum]
        have hsub : Finset.range (i.val + 1) ⊆ Finset.range N :=
          Finset.range_mono (Nat.succ_le_of_lt i.isLt)
        rw [← Finset.sum_subset hsub (fun m _ hm => by
          rw [Finset.mem_range, not_lt] at hm
          rw [finiteShift_pow_apply]; simp [not_le.mpr (Nat.lt_of_succ_le hm)])]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hle : m ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [finiteShift_pow_apply]; simp only [hle, ↓reduceDIte, mul_assoc]
      -- Reindex `m ↦ k = i.val - m`
      have hRx_reidx : (R x).ofLp i =
          ∑ k ∈ Finset.range (i.val + 1),
            (z ^ (i.val - k + 1))⁻¹ *
              ((∏ j ∈ Finset.range (i.val - k),
                if hj : k + j < N - 1 then a ⟨k + j, hj⟩ else 0 : ℝ) : ℂ) *
              (if hk : k < N then x.ofLp ⟨k, hk⟩ else 0) := by
        rw [hRx_i]
        refine Finset.sum_bij (fun m _ => i.val - m)
          (fun m hm => by rw [Finset.mem_range] at hm ⊢; omega)
          (fun m₁ hm₁ m₂ hm₂ h => by rw [Finset.mem_range] at hm₁ hm₂; omega)
          (fun k hk => ⟨i.val - k, by rw [Finset.mem_range] at hk ⊢; omega, by rw [Finset.mem_range] at hk; omega⟩)
          (fun m hm => by
            have hle : m ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hiN : i.val < N := i.isLt
            have h1 : i.val - (i.val - m) = m := by omega
            have hltN : i.val - m < N := by omega
            simp only [h1, hltN, ↓reduceDIte])
      -- Evaluate `RS_y i.val`: it is a nonnegative real cast to `ℂ`!
      have hRS_i : RS_y i.val =
          ((∑ k ∈ Finset.range (i.val + 1),
            (‖z‖ ^ (i.val - k + 1))⁻¹ *
              (∏ j ∈ Finset.range (i.val - k), wShift b (k + j)) *
              (if hk : k < N then ‖x.ofLp ⟨k, hk⟩‖ else 0) : ℝ) : ℂ) := by
        have hRS_def : RS_y = Ring.inverse (((‖z‖ : ℝ) : ℂ) • (1 : Ell2 →L[ℂ] Ell2) - weightedShift b) y := rfl
        rw [hRS_def, hS_coord y i.val, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkN : k < N := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) i.isLt
        dsimp [y]
        simp only [hkN, ↓reduceDIte]
        push_cast
        rfl
      have hRS_nn : 0 ≤ ∑ k ∈ Finset.range (i.val + 1),
          (‖z‖ ^ (i.val - k + 1))⁻¹ * (∏ j ∈ Finset.range (i.val - k), wShift b (k + j)) *
          (if hk : k < N then ‖x.ofLp ⟨k, hk⟩‖ else 0) :=
        Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => wShift_nonneg b _))
            (by split_ifs <;> positivity)
      rw [hRx_reidx, hRS_i, Complex.norm_of_nonneg hRS_nn]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk_le : k ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkN : k < N := lt_of_le_of_lt hk_le i.isLt
      simp only [hkN, ↓reduceDIte]
      rw [norm_mul, norm_mul, norm_inv, norm_pow,
        Complex.norm_of_nonneg (Finset.prod_nonneg fun j _ => by split_ifs; exact ha_nn _; rfl)]
      have hprod_le : (∏ j ∈ Finset.range (i.val - k),
          if hj : k + j < N - 1 then a ⟨k + j, hj⟩ else 0) ≤
          ∏ j ∈ Finset.range (i.val - k), wShift b (k + j) := by
        gcongr with j _
        · intro j _; split_ifs; exact ha_nn _; exact le_rfl
        · split_ifs with hj
          · exact ha_le ⟨k + j, hj⟩
          · exact wShift_nonneg b (k + j)
      gcongr
    have hnorm_le : ‖R x‖ ≤ ‖RS_y‖ := by
      have hsq : ‖R x‖ ^ 2 ≤ ‖RS_y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ell2_norm_sq_eq]
        have hsum_RS : Summable (fun k : ℕ => ‖RS_y k‖ ^ 2) := ell2_summable_sq RS_y
        have hle1 : ∑ i : Fin N, ‖(R x).ofLp i‖ ^ 2 ≤ ∑ i : Fin N, ‖RS_y i.val‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord_le i) 2
        have hle2 : ∑ i : Fin N, ‖RS_y i.val‖ ^ 2 ≤ ∑' k : ℕ, ‖RS_y k‖ ^ 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => ‖RS_y k‖ ^ 2)]
          exact hsum_RS.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
        exact hle1.trans hle2
      nlinarith [norm_nonneg (R x), norm_nonneg RS_y]
    have hS_bound := (hS ((‖z‖ : ℝ) : ℂ) hzn).2
    rw [Complex.norm_of_nonneg hz_pos.le] at hS_bound
    have hRS_norm : ‖RS_y‖ ≤ (K' / (‖z‖ - 1)) * ‖x‖ := by
      rw [← hy_norm]
      have h1 : ‖RS_y‖ ≤ ‖Ring.inverse (((‖z‖ : ℝ) : ℂ) • (1 : Ell2 →L[ℂ] Ell2) - weightedShift b)‖ * ‖y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖Ring.inverse (((‖z‖ : ℝ) : ℂ) • (1 : Ell2 →L[ℂ] Ell2) - weightedShift b)‖ ≤ K' / (‖z‖ - 1) := by
        rw [le_div_iff₀' (sub_pos.mpr hz)]; exact hS_bound
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg y))
    exact hnorm_le.trans hRS_norm
  calc
    (‖z‖ - 1) * ‖R‖ ≤ (‖z‖ - 1) * (K' / (‖z‖ - 1)) :=
      mul_le_mul_of_nonneg_left hR_le (sub_nonneg.mpr hz.le)
    _ = K' := mul_div_cancel₀ K' (sub_pos.mpr hz).ne'

end FiniteShiftComparison

end ExactKreiss
