import Conjectures.DukesSignedInvolutions.Checker
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Fourier form of the window inequality

At `t = exp (θ i)` the two sums `gf n 0 t ± gf n 1 t`, divided by `t^(n(n-1)/2)`, satisfy
real trigonometric recurrences (`gf_add`, `gf_sub`).  Extracting coefficients, the
difference `coef n p (i+2) - coef n p i` is an integral of a main term, which is bounded
below near zero, and two error terms.  `windowIneq_of_errorBound` shows that
`WindowIneq n` follows from the single analytic inequality `ErrorBound n` when `n ≥ 161`.
`ErrorBound` is proved in `ErrorBound.lean`.
-/

namespace DukesSignedInvolutions

open Finset Real intervalIntegral

/-- `sin (L θ) / sin θ` as a sum of cosines. -/
noncomputable def dir (L : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ range L, cos (((L:ℝ) - 1 - 2*j) * θ)

/-- The transposition factor in the step from rank `n` to rank `n+2`. -/
noncomputable def domF (n : ℕ) (θ : ℝ) : ℝ := 2 * cos (n*θ) * dir (n+1) θ

/-- The unrestricted-sign sum, split by the parity of the number of transpositions. -/
noncomputable def evenOdd (θ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (2, 0)
  | n+2 => (2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).1 + domF n θ * (evenOdd θ n).2,
      2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).2 + domF n θ * (evenOdd θ n).1)

/-- The alternating-sign sum. -/
noncomputable def altF (θ : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | n+2 => -2 * Complex.I * (sin ((n+1)*θ) : ℂ) * altF θ (n+1) + (domF n θ : ℂ) * altF θ n

/-- Majorant of the alternating-sign sum. -/
noncomputable def altM (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => 2 * |sin ((n+1)*θ)| * altM θ (n+1) + |domF n θ| * altM θ n

/-- Majorant of the unrestricted-sign sum. -/
noncomputable def allM (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | n+2 => 2 * |cos ((n+1)*θ)| * allM θ (n+1) + |domF n θ| * allM θ n

/-- The centre `n(n-1)/2`. -/
def mid : ℕ → ℕ
  | 0 => 0
  | n+1 => mid n + n

lemma two_mid (n : ℕ) : 2 * (mid n : ℤ) = (n:ℤ)*(n-1) := by
  induction n with
  | zero => simp [mid]
  | succ n ih =>
    have : (mid (n+1) : ℤ) = mid n + n := by simp [mid]
    rw [this]; push_cast; linear_combination ih

/-! ### The generating functions on the unit circle -/

noncomputable def cis (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

lemma cis_pow (x : ℝ) (k : ℕ) : cis x ^ k = cis (k*x) := by
  unfold cis; rw [← Complex.exp_nat_mul]; push_cast; ring_nf

lemma cis_eq (x : ℝ) : cis x = (cos x : ℂ) + (sin x : ℂ) * Complex.I := by
  unfold cis
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma cis_add_neg (x : ℝ) : cis (-x) + cis x = 2 * (cos x : ℂ) := by
  rw [cis_eq, cis_eq, cos_neg, sin_neg]; push_cast; ring

lemma cis_neg_sub (x : ℝ) : cis (-x) - cis x = -2 * Complex.I * (sin x : ℂ) := by
  rw [cis_eq, cis_eq, cos_neg, sin_neg]; push_cast; ring

/-- `1 + t^2 + ⋯ + t^(2L-2)` on the circle. -/
lemma sum_cis (L : ℕ) (θ : ℝ) :
    ∑ j ∈ range L, (cis θ ^ 2) ^ j = cis (((L:ℝ)-1)*θ) * (dir L θ : ℂ) := by
  set S : ℂ := ∑ j ∈ range L, cis ((2*(j:ℝ) - ((L:ℝ)-1))*θ) with hS
  have h1 : ∑ j ∈ range L, (cis θ ^ 2) ^ j = cis (((L:ℝ)-1)*θ) * S := by
    rw [hS, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← pow_mul, cis_pow, ← cis_add]
    congr 1
    push_cast; ring
  have h2 : S = ∑ j ∈ range L, cis (-((2*(j:ℝ) - ((L:ℝ)-1))*θ)) := by
    rw [hS, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    have e : ((L - 1 - j : ℕ) : ℝ) = (L:ℝ) - 1 - j := by
      rw [show L - 1 - j = L - (1+j) by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    congr 1
    rw [e]; ring
  have h3 : S = (dir L θ : ℂ) := by
    have h4 : S + S = 2 * (dir L θ : ℂ) := by
      conv_lhs => arg 2; rw [h2]
      rw [hS, ← sum_add_distrib, dir]
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [add_comm, cis_add_neg]
      push_cast
      rw [← Complex.cos_neg]
      ring_nf
    linear_combination h4 / 2
  rw [h1, h3]

lemma cis_factor (n : ℕ) (θ : ℝ) :
    (∑ r : Fin (n+1), (cis θ ^ (2*(n - r.val)+1) + cis θ ^ (2*(n - r.val)+1 + 4*r.val))) =
      cis ((2*(n:ℝ)+1)*θ) * (domF n θ : ℂ) := by
  have h : cis θ + cis θ ^ (2*n+1) = cis (((n:ℝ)+1)*θ) * (2 * (cos (n*θ) : ℂ)) := by
    rw [← cis_add_neg, mul_add, ← cis_add, ← cis_add, cis_pow]
    congr 1
    · congr 1; ring
    · congr 1; push_cast; ring
  rw [sum_pow_split, sum_cis, h, domF]
  have : cis ((2*(n:ℝ)+1)*θ) = cis (((n:ℝ)+1)*θ) * cis ((((n+1 : ℕ):ℝ)-1)*θ) := by
    rw [← cis_add]; congr 1; push_cast; ring
  rw [this]; push_cast; ring

lemma mid_two (n : ℕ) (θ : ℝ) :
    cis ((mid (n+2) : ℝ)*θ) = cis (((n:ℝ)+1)*θ) * cis ((mid (n+1) : ℝ)*θ) ∧
    cis ((mid (n+2) : ℝ)*θ) = cis ((2*(n:ℝ)+1)*θ) * cis ((mid n : ℝ)*θ) := by
  have e1 : (mid (n+2) : ℝ) = mid (n+1) + (n+1) := by
    change (((mid (n+1) + (n+1) : ℕ)) : ℝ) = _
    push_cast; ring
  have e2 : (mid (n+1) : ℝ) = mid n + n := by
    change (((mid n + n : ℕ)) : ℝ) = _
    push_cast; ring
  constructor <;> rw [← cis_add] <;> congr 1
  · rw [e1]; ring
  · rw [e1, e2]; ring

lemma gf_add (θ : ℝ) (n : ℕ) : gf n 0 (cis θ) + gf n 1 (cis θ) =
    cis ((mid n : ℝ)*θ) * (((evenOdd θ n).1 + (evenOdd θ n).2 : ℝ) : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      rw [gf_zero 0 (by norm_num), gf_zero 1 (by norm_num)]
      simp [mid, evenOdd, cis]
    | 1, _ =>
      rw [gf_one 0 (by norm_num), gf_one 1 (by norm_num)]
      simp [mid, evenOdd, cis]
      norm_num
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have hz : cis θ ^ (2*n+2) = cis (((n:ℝ)+1)*θ) * cis (((n:ℝ)+1)*θ) := by
        rw [cis_pow, ← cis_add]; congr 1; push_cast; ring
      have hc : 1 + cis θ ^ (2*n+2) = cis (((n:ℝ)+1)*θ) * (2 * (cos ((n+1)*θ) : ℂ)) := by
        rw [hz, ← cis_add_neg, mul_add, ← cis_add (((n:ℝ)+1)*θ) (-(((n:ℝ)+1)*θ)), add_neg_cancel]
        simp [cis]
      have key : gf (n+2) 0 (cis θ) + gf (n+2) 1 (cis θ) =
          (1 + cis θ ^ (2*n+2)) * (gf (n+1) 0 (cis θ) + gf (n+1) 1 (cis θ)) +
          (∑ r : Fin (n+1), (cis θ ^ (2*(n - r.val)+1) + cis θ ^ (2*(n - r.val)+1 + 4*r.val))) *
            (gf n 0 (cis θ) + gf n 1 (cis θ)) := by
        rw [gf_rec n 0 (by norm_num), gf_rec n 1 (by norm_num), Nat.sub_zero, Nat.sub_self]
        ring
      rw [key, h0, h1, cis_factor, hc]
      obtain ⟨m1, m2⟩ := mid_two n θ
      simp only [evenOdd]
      push_cast
      linear_combination (-(2 * Complex.cos (((n:ℂ)+1)*θ) *
          (((evenOdd θ (n+1)).1 : ℂ) + (evenOdd θ (n+1)).2))) * m1 -
        ((domF n θ : ℂ) * (((evenOdd θ n).1 : ℂ) + (evenOdd θ n).2)) * m2

lemma gf_sub (θ : ℝ) (n : ℕ) :
    gf n 0 (cis θ) - gf n 1 (cis θ) = cis ((mid n : ℝ)*θ) * altF θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      rw [gf_zero 0 (by norm_num), gf_zero 1 (by norm_num)]
      simp [mid, altF, cis]
    | 1, _ =>
      rw [gf_one 0 (by norm_num), gf_one 1 (by norm_num)]
      simp [altF]
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have hz : cis θ ^ (2*n+2) = cis (((n:ℝ)+1)*θ) * cis (((n:ℝ)+1)*θ) := by
        rw [cis_pow, ← cis_add]; congr 1; push_cast; ring
      have hc : 1 - cis θ ^ (2*n+2) =
          cis (((n:ℝ)+1)*θ) * (-2 * Complex.I * (sin ((n+1)*θ) : ℂ)) := by
        rw [hz, ← cis_neg_sub, mul_sub, ← cis_add (((n:ℝ)+1)*θ) (-(((n:ℝ)+1)*θ)), add_neg_cancel]
        simp [cis]
      have key : gf (n+2) 0 (cis θ) - gf (n+2) 1 (cis θ) =
          (1 - cis θ ^ (2*n+2)) * (gf (n+1) 0 (cis θ) - gf (n+1) 1 (cis θ)) +
          (∑ r : Fin (n+1), (cis θ ^ (2*(n - r.val)+1) + cis θ ^ (2*(n - r.val)+1 + 4*r.val))) *
            (gf n 0 (cis θ) - gf n 1 (cis θ)) := by
        rw [gf_rec n 0 (by norm_num), gf_rec n 1 (by norm_num), Nat.sub_zero, Nat.sub_self]
        ring
      rw [key, h0, h1, cis_factor, hc]
      obtain ⟨m1, m2⟩ := mid_two n θ
      simp only [altF]
      linear_combination (-(-2 * Complex.I * (sin ((n+1)*θ) : ℂ) * altF θ (n+1))) * m1 -
        ((domF n θ : ℂ) * altF θ n) * m2

/-! ### Symmetries -/

lemma dir_neg (L : ℕ) (θ : ℝ) : dir L (-θ) = dir L θ := by
  unfold dir; simp [mul_neg]

lemma domF_neg (n : ℕ) (θ : ℝ) : domF n (-θ) = domF n θ := by
  unfold domF; rw [dir_neg]; simp [mul_neg]

lemma cos_nat_reflect (m : ℤ) (θ : ℝ) : cos (m*(π-θ)) = (-1)^m * cos (m*θ) := by
  rw [mul_sub, cos_int_mul_pi_sub]

lemma domF_reflect (n : ℕ) (θ : ℝ) : domF n (π-θ) = domF n θ := by
  have h : dir (n+1) (π-θ) = (-1)^n * dir (n+1) θ := by
    unfold dir
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have e : (((n+1 : ℕ):ℝ) - 1 - 2*j) = (((n:ℤ) - 2*j : ℤ) : ℝ) := by push_cast; ring
    rw [e, cos_nat_reflect]
    congr 1
    rw [zpow_sub₀ (by norm_num), zpow_mul]
    norm_num
  have h' : cos (n*(π-θ)) = (-1)^n * cos (n*θ) := by
    simpa using cos_nat_reflect (n:ℤ) θ
  unfold domF
  rw [h, h']
  have : ((-1:ℝ)^n) * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (2 * cos (n*θ) * dir (n+1) θ) * this

lemma altM_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ altM θ n ∧ 0 ≤ altM θ (n+1) := by
  induction n with
  | zero => simp [altM]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have := ih.1; have := ih.2
    rw [altM]; positivity

lemma allM_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ allM θ n ∧ 0 ≤ allM θ (n+1) := by
  induction n with
  | zero => simp [allM]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have := ih.1; have := ih.2
    rw [allM]; positivity

lemma altF_le (θ : ℝ) (n : ℕ) : ‖altF θ n‖ ≤ altM θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [altF, altM]
    | 1, _ => simp [altF, altM]
    | n+2, ih =>
      rw [altF, altM]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_mul]
        simp only [norm_neg, RCLike.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ih (n+1) (by omega)) (by positivity)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ih n (by omega)) (abs_nonneg _)

lemma evenOdd_le (θ : ℝ) (n : ℕ) : |(evenOdd θ n).1| + |(evenOdd θ n).2| ≤ allM θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [evenOdd, allM]
    | 1, _ => simp [evenOdd, allM]
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have key : ∀ a b c d : ℝ, |2 * cos ((n+1)*θ) * a + domF n θ * b| +
          |2 * cos ((n+1)*θ) * c + domF n θ * d| ≤
          2 * |cos ((n+1)*θ)| * (|a| + |c|) + |domF n θ| * (|d| + |b|) := by
        intro a b c d
        have := abs_add_le (2 * cos ((n+1)*θ) * a) (domF n θ * b)
        have := abs_add_le (2 * cos ((n+1)*θ) * c) (domF n θ * d)
        simp only [abs_mul, Nat.abs_ofNat] at *
        linarith
      rw [allM]
      simp only [evenOdd]
      refine (key _ _ _ _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)

lemma altM_neg (θ : ℝ) (n : ℕ) : altM (-θ) n = altM θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n+2, ih =>
      rw [altM, altM, ih n (by omega), ih (n+1) (by omega), domF_neg, mul_neg, sin_neg, abs_neg]

lemma altM_reflect (θ : ℝ) (n : ℕ) : altM (π-θ) n = altM θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n+2, ih =>
      have h : |sin ((n+1)*(π-θ))| = |sin ((n+1)*θ)| := by
        have e : ((n:ℝ)+1)*(π-θ) = ((n+1 : ℕ):ℝ)*π - (n+1)*θ := by push_cast; ring
        rw [e, sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_neg_one_pow, one_mul]
      rw [altM, altM, ih n (by omega), ih (n+1) (by omega), domF_reflect, h]

lemma evenOdd_neg (θ : ℝ) (n : ℕ) : evenOdd (-θ) n = evenOdd θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n+2, ih =>
      rw [evenOdd, evenOdd, ih n (by omega), ih (n+1) (by omega), domF_neg, mul_neg, cos_neg]

lemma evenOdd_reflect (θ : ℝ) (n : ℕ) :
    (evenOdd (π-θ) n).1 = (-1)^(mid n) * (evenOdd θ n).1 ∧
    (evenOdd (π-θ) n).2 = -((-1)^(mid n) * (evenOdd θ n).2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [evenOdd, mid]
    | 1, _ => simp [evenOdd, mid]
    | n+2, ih =>
      obtain ⟨a0, b0⟩ := ih n (by omega)
      obtain ⟨a1, b1⟩ := ih (n+1) (by omega)
      have h : cos ((n+1)*(π-θ)) = (-1)^(n+1) * cos ((n+1)*θ) := by
        have := cos_nat_reflect ((n+1 : ℕ) : ℤ) θ
        rw [zpow_natCast] at this
        simpa using this
      have s1 : (-1:ℝ)^(mid (n+2)) = (-1)^(n+1) * (-1)^(mid (n+1)) := by
        rw [← pow_add]; congr 1; change mid (n+1) + (n+1) = _; omega
      have s2 : (-1:ℝ)^(mid (n+2)) = -(-1)^(mid n) := by
        have : mid (n+2) = mid n + (2*n+1) := by
          change mid n + n + (n+1) = _; omega
        rw [this, pow_add, pow_succ, pow_mul]; simp
      simp only [evenOdd, a0, b0, a1, b1, h, domF_reflect]
      constructor
      · linear_combination (-(2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).1)) * s1 -
          (domF n θ * (evenOdd θ n).2) * s2
      · linear_combination (2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).2) * s1 +
          (domF n θ * (evenOdd θ n).1) * s2

lemma continuous_dir (L : ℕ) : Continuous (dir L) := by unfold dir; fun_prop

lemma continuous_domF (n : ℕ) : Continuous (domF n) := by
  have := continuous_dir (n+1); unfold domF; fun_prop

lemma continuous_evenOdd (n : ℕ) :
    Continuous (fun θ => (evenOdd θ n).1) ∧ Continuous (fun θ => (evenOdd θ n).2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [evenOdd, continuous_const]
    | 1, _ => simp [evenOdd, continuous_const]
    | n+2, ih =>
      obtain ⟨a0, b0⟩ := ih n (by omega)
      obtain ⟨a1, b1⟩ := ih (n+1) (by omega)
      have := continuous_domF n
      simp only [evenOdd]
      exact ⟨by fun_prop, by fun_prop⟩

lemma continuous_altF (n : ℕ) : Continuous (fun θ => altF θ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [altF, continuous_const]
    | 1, _ => simp [altF, continuous_const]
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have := continuous_domF n
      simp only [altF]
      fun_prop

lemma continuous_altM (n : ℕ) : Continuous (fun θ => altM θ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [altM, continuous_const]
    | 1, _ => simp [altM, continuous_const]
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have := continuous_domF n
      simp only [altM]
      fun_prop

lemma continuous_allM (n : ℕ) : Continuous (fun θ => allM θ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [allM, continuous_const]
    | 1, _ => simp [allM, continuous_const]
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have := continuous_domF n
      simp only [allM]
      fun_prop

/-! ### Coefficient extraction -/

lemma integral_cis (m : ℤ) : ∫ θ in (-π)..π, cis (m*θ) = if m = 0 then 2*(π:ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp [cis, two_mul]
  · have hm : (m:ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e : (fun θ : ℝ => cis (m*θ)) = fun θ : ℝ => Complex.exp (((m:ℂ)*Complex.I) * θ) := by
      funext θ; unfold cis; push_cast; ring_nf
    rw [e, integral_exp_mul_complex hm]
    have : Complex.exp ((m:ℂ)*Complex.I*(π:ℝ)) = Complex.exp ((m:ℂ)*Complex.I*((-π : ℝ))) := by
      have : (m:ℂ)*Complex.I*(π:ℝ) =
          (m:ℂ)*Complex.I*((-π : ℝ)) + m * (2*π*Complex.I) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div]

lemma integral_coeff (n p k : ℕ) :
    ∫ θ in (-π)..π, cis (-(k:ℝ)*θ) * gf n p (cis θ) = 2*(π:ℂ) * freq n p k := by
  have e : ∀ θ : ℝ, cis (-(k:ℝ)*θ) * gf n p (cis θ) =
      ∑ j ∈ range (n*(n-1)+1+k), (freq n p j : ℂ) * cis ((((j:ℤ)-k : ℤ) : ℝ)*θ) := by
    intro θ
    have : gf n p (cis θ) = ∑ j ∈ range (n*(n-1)+1+k), (freq n p j : ℂ) * cis θ ^ j := by
      rw [gf_eq_sum]
      refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      have : n*(n-1) < j := by rw [mem_range] at hj; omega
      rw [freq_eq_zero this]; simp
    rw [this, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : cis ((((j:ℤ)-k : ℤ) : ℝ)*θ) = cis (-(k:ℝ)*θ) * cis θ ^ j := by
      rw [cis_pow, ← cis_add]; congr 1; push_cast; ring
    rw [this]; ring
  simp only [e]
  rw [integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, integral_cis]
    rw [sum_eq_single k]
    · simp [mul_comm]
    · intro j _ hj
      rw [ite_eq_right (by omega), mul_zero]
    · intro hk
      have : n*(n-1) < k := by rw [mem_range] at hk; omega
      rw [freq_eq_zero this]; simp
  · intro j _
    apply Continuous.intervalIntegrable
    unfold cis; fun_prop

/-- The part of `evenOdd` selected by the parity of the length `i`. -/
noncomputable def sel (i n : ℕ) (θ : ℝ) : ℝ :=
  if Even i then (evenOdd θ n).1 else (evenOdd θ n).2

lemma continuous_sel (i n : ℕ) : Continuous (sel i n) := by
  unfold sel
  split_ifs
  · exact (continuous_evenOdd n).1
  · exact (continuous_evenOdd n).2

lemma abs_sel_le (i n : ℕ) (θ : ℝ) : |sel i n θ| ≤ allM θ n := by
  have := evenOdd_le θ n
  unfold sel
  split_ifs
  · linarith [abs_nonneg (evenOdd θ n).2]
  · linarith [abs_nonneg (evenOdd θ n).1]

lemma integral_symm_half (f : ℝ → ℝ) (hf : Continuous f) (he : ∀ θ, f (-θ) = f θ) :
    ∫ θ in (-π)..π, f θ = 2 * ∫ θ in (0:ℝ)..(π/2), (f θ + f (π-θ)) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hf.intervalIntegrable a b
  have h1 : ∫ θ in (-π)..0, f θ = ∫ θ in (0:ℝ)..π, f θ := by
    have := integral_comp_neg (a := 0) (b := π) f
    rw [neg_zero] at this
    rw [← this]
    simp only [he]
  have h2 : ∫ θ in (π/2)..π, f θ = ∫ θ in (0:ℝ)..(π/2), f (π-θ) := by
    rw [integral_comp_sub_left, sub_zero]
    congr 1
    ring
  have h3 : IntervalIntegrable (fun θ => f (π-θ)) MeasureTheory.volume 0 (π/2) :=
    (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals (hi (-π) 0) (hi 0 π), h1, integral_add (hi _ _) h3,
    ← h2, integral_add_adjacent_intervals (hi _ _) (hi _ _), two_mul]

/-- The difference of two coefficients as a main integral and an error. -/
theorem coef_diff (n p i : ℕ) (hp : p < 2) :
    |π/2 * ((freq n p (i+2) : ℝ) - freq n p i) +
      ∫ θ in (0:ℝ)..(π/2), sin θ * sin ((((i:ℤ)+1-mid n : ℤ) : ℝ)*θ) * sel i n θ|
      ≤ ∫ θ in (0:ℝ)..(π/2), sin θ * altM θ n := by
  set x : ℤ := (i:ℤ)+1-mid n with hx
  set ε : ℝ := (-1)^p with hε
  set M : ℝ → ℝ := fun θ => sin θ * sin (x*θ) * ((evenOdd θ n).1 + (evenOdd θ n).2) with hM
  set E : ℝ → ℝ := fun θ => sin θ * (ε * (-Complex.I * cis (-(x:ℝ)*θ) * altF θ n).re) with hE
  have hcF := continuous_altF n
  have hc1 := (continuous_evenOdd n).1
  have hc2 := (continuous_evenOdd n).2
  have hcM : Continuous M := by rw [hM]; fun_prop
  have hcE : Continuous E := by
    rw [hE]; unfold cis; fun_prop
  -- the pointwise identity
  have hpt : ∀ θ : ℝ, ((cis (-((i+2 : ℕ):ℝ)*θ) * gf n p (cis θ) -
      cis (-(i:ℝ)*θ) * gf n p (cis θ))).re = -M θ + E θ := by
    intro θ
    have hg : gf n p (cis θ) = cis ((mid n : ℝ)*θ) *
        ((((evenOdd θ n).1 + (evenOdd θ n).2 : ℝ) : ℂ) + (ε:ℂ) * altF θ n) / 2 := by
      have a := gf_add θ n
      have s := gf_sub θ n
      rw [hε]
      interval_cases p
      · push_cast at a s ⊢; linear_combination (a + s) / 2
      · push_cast at a s ⊢; linear_combination (a - s) / 2
    have hc : cis (-((i+2 : ℕ):ℝ)*θ) * cis ((mid n : ℝ)*θ) - cis (-(i:ℝ)*θ) * cis ((mid n : ℝ)*θ)
        = -2 * Complex.I * (sin θ : ℂ) * cis (-(x:ℝ)*θ) := by
      have e1 : cis (-((i+2 : ℕ):ℝ)*θ) * cis ((mid n : ℝ)*θ) = cis (-(x:ℝ)*θ) * cis (-θ) := by
        rw [← cis_add, ← cis_add]; congr 1; rw [hx]; push_cast; ring
      have e2 : cis (-(i:ℝ)*θ) * cis ((mid n : ℝ)*θ) = cis (-(x:ℝ)*θ) * cis θ := by
        rw [← cis_add, ← cis_add]; congr 1; rw [hx]; push_cast; ring
      rw [e1, e2, ← mul_sub, cis_neg_sub]; ring
    have h : cis (-((i+2 : ℕ):ℝ)*θ) * gf n p (cis θ) - cis (-(i:ℝ)*θ) * gf n p (cis θ) =
        (sin θ : ℂ) * ((-Complex.I * cis (-(x:ℝ)*θ)) *
          ((((evenOdd θ n).1 + (evenOdd θ n).2 : ℝ) : ℂ)) +
          (ε:ℂ) * (-Complex.I * cis (-(x:ℝ)*θ) * altF θ n)) := by
      rw [hg]
      linear_combination (((((evenOdd θ n).1 + (evenOdd θ n).2 : ℝ) : ℂ) +
        (ε:ℂ) * altF θ n) / 2) * hc
    have hre : (-Complex.I * cis (-(x:ℝ)*θ)).re = -sin (x*θ) := by
      have : -Complex.I * cis (-(x:ℝ)*θ) =
          ((-sin (x*θ) : ℝ) : ℂ) + ((-cos (x*θ) : ℝ) : ℂ) * Complex.I := by
        rw [cis_eq, neg_mul (x:ℝ) θ, cos_neg, sin_neg]
        push_cast
        linear_combination (Complex.sin ((x:ℂ)*θ)) * Complex.I_sq
      rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero]
    rw [h, Complex.re_ofReal_mul, Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul, hre,
      hM, hE]
    ring
  have hint : ∀ k : ℕ, IntervalIntegrable (fun θ => cis (-(k:ℝ)*θ) * gf n p (cis θ))
      MeasureTheory.volume (-π) π := by
    intro k
    apply Continuous.intervalIntegrable
    unfold gf cis; fun_prop
  have htot : 2*π * ((freq n p (i+2) : ℝ) - freq n p i) = ∫ θ in (-π)..π, (-M θ + E θ) := by
    have h := congrArg Complex.re (congrArg₂ (· - ·) (integral_coeff n p (i+2))
      (integral_coeff n p i))
    rw [← integral_sub (hint (i+2)) (hint i)] at h
    have hr := Complex.reCLM.intervalIntegral_comp_comm ((hint (i+2)).sub (hint i))
    simp only [Complex.reCLM_apply, hpt] at hr
    rw [hr, h]
    simp [Complex.mul_re]
    ring
  -- the main part
  have hMeven : ∀ θ, M (-θ) = M θ := by
    intro θ
    simp only [hM, evenOdd_neg, mul_neg, sin_neg]
    ring
  have hMhalf : ∀ θ, M θ + M (π-θ) = 2 * (sin θ * sin (x*θ) * sel i n θ) := by
    intro θ
    obtain ⟨r1, r2⟩ := evenOdd_reflect θ n
    have hs : sin (x*(π-θ)) = -((-1:ℝ)^x * sin (x*θ)) := by
      rw [mul_sub, sin_int_mul_pi_sub]
    have hsign : (-1:ℝ)^x * (-1)^(mid n) = if Even i then -1 else 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
        show x + (mid n : ℤ) = ((i+1 : ℕ):ℤ) by rw [hx]; push_cast; ring, zpow_natCast, pow_succ]
      split_ifs with h
      · rw [h.neg_one_pow]; ring
      · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
    simp only [hM, sin_pi_sub, hs, r1, r2, sel]
    split_ifs at hsign ⊢
    · linear_combination (-(sin θ * sin (x*θ) * ((evenOdd θ n).1 - (evenOdd θ n).2))) * hsign
    · linear_combination (-(sin θ * sin (x*θ) * ((evenOdd θ n).1 - (evenOdd θ n).2))) * hsign
  have hMint : ∫ θ in (-π)..π, M θ =
      4 * ∫ θ in (0:ℝ)..(π/2), sin θ * sin (x*θ) * sel i n θ := by
    rw [integral_symm_half M hcM hMeven]
    simp only [hMhalf]
    rw [intervalIntegral.integral_const_mul]
    ring
  -- the error part
  have hEbound : |∫ θ in (-π)..π, E θ| ≤ 4 * ∫ θ in (0:ℝ)..(π/2), sin θ * altM θ n := by
    set N : ℝ → ℝ := fun θ => |sin θ| * altM θ n with hN
    have hcN : Continuous N := by
      have := continuous_altM n
      rw [hN]; fun_prop
    have h1 : |∫ θ in (-π)..π, E θ| ≤ ∫ θ in (-π)..π, N θ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (by linarith [pi_pos]) (Filter.Eventually.of_forall
        fun θ _ => ?_) (hcN.intervalIntegrable _ _)
      rw [Real.norm_eq_abs, hE, hN]
      simp only [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hε1 : |ε| = 1 := by rw [hε, abs_neg_one_pow]
      rw [hε1, one_mul]
      refine (Complex.abs_re_le_norm _).trans ?_
      have : ‖cis (-(x:ℝ)*θ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, this, one_mul]
      exact altF_le θ n
    have h2 : ∫ θ in (-π)..π, N θ = 4 * ∫ θ in (0:ℝ)..(π/2), sin θ * altM θ n := by
      rw [integral_symm_half N hcN (fun θ => by simp only [hN, altM_neg, sin_neg, abs_neg])]
      have : ∫ θ in (0:ℝ)..(π/2), (N θ + N (π-θ)) =
          ∫ θ in (0:ℝ)..(π/2), 2 * (sin θ * altM θ n) := by
        refine integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le (by positivity)] at hθ
        have : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
        simp only [hN, sin_pi_sub, altM_reflect, abs_of_nonneg this]
        ring
      rw [this, intervalIntegral.integral_const_mul]
      ring
    exact h1.trans h2.le
  have hsum : ∫ θ in (-π)..π, (-M θ + E θ) =
      -(∫ θ in (-π)..π, M θ) + ∫ θ in (-π)..π, E θ := by
    rw [integral_add (f := fun θ => -M θ) (g := E) (hcM.neg.intervalIntegrable _ _)
      (hcE.intervalIntegrable _ _),
      intervalIntegral.integral_neg]
  have h := htot
  rw [hsum, hMint] at h
  have : π/2 * ((freq n p (i+2) : ℝ) - freq n p i) +
      ∫ θ in (0:ℝ)..(π/2), sin θ * sin (x*θ) * sel i n θ = (∫ θ in (-π)..π, E θ) / 4 := by
    linarith
  rw [this, abs_div, Nat.abs_ofNat]
  linarith

/-! ### The main term near zero -/

lemma mul_lower {X Y a b : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : 1 - a ≤ X) (h2 : 1 - b ≤ Y) : 1 - (a+b) ≤ X*Y := by
  rcases le_total a 1 with h | h
  swap
  · nlinarith [mul_nonneg hX hY]
  rcases le_total b 1 with h' | h'
  swap
  · nlinarith [mul_nonneg hX hY]
  nlinarith [mul_le_mul h1 h2 (by linarith) hX, mul_nonneg ha hb]

lemma sum_sq_offsets (m : ℕ) :
    ∑ j ∈ range (m+1), ((m:ℝ) - 2*j)^2 = (m:ℝ)*(m+1)*(m+2)/3 := by
  have h1 : ∀ k : ℕ, ∑ j ∈ range k, (j:ℝ) = k*(k-1)/2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  have h2 : ∀ k : ℕ, ∑ j ∈ range k, (j:ℝ)^2 = k*(k-1)*(2*k-1)/6 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  have e : ∀ j : ℕ, ((m:ℝ) - 2*j)^2 = (m:ℝ)^2 - 4*m*j + 4*(j:ℝ)^2 := fun j => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, h1, h2]
  push_cast; ring

lemma dir_lower (m : ℕ) (θ : ℝ) :
    ((m:ℝ)+1) * (1 - θ^2 * (m*(m+2)/6)) ≤ dir (m+1) θ := by
  have h : ∑ j ∈ range (m+1), (1 - (((m:ℝ) - 2*j)*θ)^2/2) ≤ dir (m+1) θ := by
    unfold dir
    refine sum_le_sum fun j _ => ?_
    have e : (((m+1 : ℕ):ℝ) - 1 - 2*j) = (m:ℝ) - 2*j := by push_cast; ring
    rw [e]
    exact one_sub_sq_div_two_le_cos
  have e : ∑ j ∈ range (m+1), (1 - (((m:ℝ) - 2*j)*θ)^2/2) =
      (m+1) - θ^2/2 * ∑ j ∈ range (m+1), ((m:ℝ) - 2*j)^2 := by
    rw [mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [e, sum_sq_offsets] at h
  linear_combination h

lemma dir_nonneg (m : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h : (m:ℝ)*θ ≤ π/2) : 0 ≤ dir (m+1) θ := by
  unfold dir
  refine sum_nonneg fun j hj => ?_
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
  have e : (((m+1 : ℕ):ℝ) - 1 - 2*j) = (m:ℝ) - 2*j := by push_cast; ring
  rw [e]
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have h1 : -(m:ℝ)*θ ≤ ((m:ℝ) - 2*j)*θ := mul_le_mul_of_nonneg_right (by linarith) h0
  have h2 : ((m:ℝ) - 2*j)*θ ≤ (m:ℝ)*θ := mul_le_mul_of_nonneg_right (by linarith) h0
  exact cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

/-- Near zero each part is nonnegative and at least a fixed share of its value at zero. -/
lemma evenOdd_lower (θ : ℝ) (h0 : 0 ≤ θ) (N : ℕ) (hN : (N:ℝ)*θ ≤ π/2) (n : ℕ) (hn : n ≤ N) :
    (0 ≤ (evenOdd θ n).1 ∧ (evenOdd 0 n).1 * (1 - θ^2*(n:ℝ)^3/6) ≤ (evenOdd θ n).1) ∧
    (0 ≤ (evenOdd θ n).2 ∧ (evenOdd 0 n).2 * (1 - θ^2*(n:ℝ)^3/6) ≤ (evenOdd θ n).2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih, hn with
    | 0, _, _ => simp [evenOdd]
    | 1, _, _ =>
      simp only [evenOdd]
      refine ⟨⟨by norm_num, ?_⟩, le_rfl, by simp⟩
      push_cast
      nlinarith [sq_nonneg θ]
    | n+2, ih, hn =>
      have H0 := ih n (by omega) (by omega)
      have H1 := ih (n+1) (by omega) (by omega)
      have hn1 : ((n:ℝ)+1)*θ ≤ π/2 := le_trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : n+1 ≤ N)) h0) hN
      have hn0 : (n:ℝ)*θ ≤ π/2 := le_trans (mul_le_mul_of_nonneg_right
        (by linarith) h0) hn1
      have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg _
      have hc1 : 0 ≤ cos ((n+1)*θ) :=
        cos_nonneg_of_mem_Icc ⟨le_trans (by linarith [pi_pos]) (mul_nonneg (by linarith) h0), hn1⟩
      have hc0 : 0 ≤ cos (n*θ) :=
        cos_nonneg_of_mem_Icc ⟨le_trans (by linarith [pi_pos]) (mul_nonneg hn' h0), hn0⟩
      have hd := dir_nonneg n θ h0 hn0
      have hD : 0 ≤ domF n θ := by unfold domF; positivity
      have hD0 : domF n 0 = 2*((n:ℝ)+1) := by
        unfold domF dir
        simp
      have hC0 : cos (((n:ℝ)+1)*0) = 1 := by simp
      -- relative lower bounds for the two factors
      set L : ℕ → ℝ := fun k => 1 - θ^2*(k:ℝ)^3/6 with hL
      have single : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u * L (n+1) ≤ v →
          (2*u) * L (n+2) ≤ 2 * cos ((n+1)*θ) * v := by
        intro u v hu hv h
        have a := @one_sub_sq_div_two_le_cos (((n:ℝ)+1)*θ)
        have key : L (n+2) ≤ cos ((n+1)*θ) * max (L (n+1)) 0 := by
          have := mul_lower (X := cos ((n+1)*θ)) (Y := max (L (n+1)) 0)
            (a := (((n:ℝ)+1)*θ)^2/2) (b := θ^2*((n+1 : ℕ):ℝ)^3/6) hc1 (le_max_right _ _)
            (by positivity) (by positivity) a (le_max_left _ _)
          refine le_trans ?_ this
          rw [hL]; push_cast
          nlinarith [mul_nonneg (sq_nonneg θ) hn', mul_nonneg (sq_nonneg θ) (mul_nonneg hn' hn'),
            sq_nonneg θ]
        have hm : u * max (L (n+1)) 0 ≤ v := by
          rw [mul_max_of_nonneg _ _ hu, mul_zero]; exact max_le h hv
        have := mul_le_mul_of_nonneg_left hm hc1
        nlinarith [mul_le_mul_of_nonneg_left key hu]
      have double : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u * L n ≤ v →
          (2*((n:ℝ)+1) * u) * L (n+2) ≤ domF n θ * v := by
        intro u v hu hv h
        have a := @one_sub_sq_div_two_le_cos ((n:ℝ)*θ)
        have b := dir_lower n θ
        have hd' : 1 - θ^2 * (n*(n+2)/6) ≤ dir (n+1) θ / (n+1) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hd0 : 0 ≤ dir (n+1) θ / (n+1) := by positivity
        have h1 := mul_lower hc0 hd0 (by positivity) (by positivity) a hd'
        have key : L (n+2) ≤ (cos (n*θ) * (dir (n+1) θ / (n+1))) * max (L n) 0 := by
          have := mul_lower (X := cos (n*θ) * (dir (n+1) θ / (n+1))) (Y := max (L n) 0)
            (a := ((n:ℝ)*θ)^2/2 + θ^2 * (n*(n+2)/6)) (b := θ^2*(n:ℝ)^3/6)
            (mul_nonneg hc0 hd0) (le_max_right _ _)
            (by positivity) (by positivity) h1 (le_max_left _ _)
          refine le_trans ?_ this
          rw [hL]; push_cast
          nlinarith [mul_nonneg (sq_nonneg θ) hn', mul_nonneg (sq_nonneg θ) (mul_nonneg hn' hn'),
            sq_nonneg θ]
        have hm : u * max (L n) 0 ≤ v := by
          rw [mul_max_of_nonneg _ _ hu, mul_zero]; exact max_le h hv
        have e : domF n θ = 2*((n:ℝ)+1) * (cos (n*θ) * (dir (n+1) θ / (n+1))) := by
          unfold domF
          have : ((n:ℝ)+1) ≠ 0 := by positivity
          field_simp
        rw [e]
        have h3 := mul_le_mul_of_nonneg_left key (show 0 ≤ 2*((n:ℝ)+1)*u by positivity)
        have h4 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*((n:ℝ)+1) *
          (cos (n*θ) * (dir (n+1) θ / (n+1))) by positivity)
        nlinarith [h3, h4]
      have nz : ∀ k, (0 ≤ (evenOdd 0 k).1 ∧ 0 ≤ (evenOdd 0 k).2) := by
        intro k
        have : ∀ k, (0 ≤ (evenOdd 0 k).1 ∧ 0 ≤ (evenOdd 0 k).2) ∧
            (0 ≤ (evenOdd 0 (k+1)).1 ∧ 0 ≤ (evenOdd 0 (k+1)).2) := by
          intro k
          induction k with
          | zero => simp [evenOdd]
          | succ k ih =>
            refine ⟨ih.2, ?_⟩
            have hD : 0 ≤ domF k 0 := by
              unfold domF dir; simp; positivity
            obtain ⟨⟨a, b⟩, c, d⟩ := ih
            simp only [evenOdd, mul_zero, cos_zero, mul_one]
            exact ⟨by positivity, by positivity⟩
        exact (this k).1
      obtain ⟨⟨a0, a0'⟩, b0, b0'⟩ := H0
      obtain ⟨⟨a1, a1'⟩, b1, b1'⟩ := H1
      have z0 := nz n
      have z1 := nz (n+1)
      have e1 : (evenOdd 0 (n+2)).1 = 2 * (evenOdd 0 (n+1)).1 +
          2*((n:ℝ)+1) * (evenOdd 0 n).2 := by
        simp only [evenOdd, hC0, hD0, mul_one]
      have e2 : (evenOdd 0 (n+2)).2 = 2 * (evenOdd 0 (n+1)).2 +
          2*((n:ℝ)+1) * (evenOdd 0 n).1 := by
        simp only [evenOdd, hC0, hD0, mul_one]
      have r1 : (evenOdd θ (n+2)).1 = 2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).1 +
          domF n θ * (evenOdd θ n).2 := by simp only [evenOdd]
      have r2 : (evenOdd θ (n+2)).2 = 2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).2 +
          domF n θ * (evenOdd θ n).1 := by simp only [evenOdd]
      refine ⟨⟨by rw [r1]; positivity, ?_⟩, by rw [r2]; positivity, ?_⟩
      · rw [e1, r1, add_mul]
        exact add_le_add (single _ _ z1.1 a1 a1') (double _ _ z0.2 b0 b0')
      · rw [e2, r2, add_mul]
        exact add_le_add (single _ _ z1.2 b1 b1') (double _ _ z0.1 a0 a0')

/-- From rank 5 on each parity of the number of transpositions has a share of `2/5`. -/
lemma share (n : ℕ) (hn : 5 ≤ n) :
    2/5 * (total n : ℝ) ≤ (evenOdd 0 n).1 ∧ 2/5 * (total n : ℝ) ≤ (evenOdd 0 n).2 := by
  have hD : ∀ k : ℕ, domF k 0 = 2*((k:ℝ)+1) := fun k => by unfold domF dir; simp
  have r : ∀ k, evenOdd 0 (k+2) =
      (2 * (evenOdd 0 (k+1)).1 + 2*((k:ℝ)+1) * (evenOdd 0 k).2,
       2 * (evenOdd 0 (k+1)).2 + 2*((k:ℝ)+1) * (evenOdd 0 k).1) := by
    intro k
    simp only [evenOdd, hD, mul_zero, cos_zero, mul_one]
  have key : ∀ k, 5 ≤ k →
      (2/5 * (total k : ℝ) ≤ (evenOdd 0 k).1 ∧ 2/5 * (total k : ℝ) ≤ (evenOdd 0 k).2) ∧
      (2/5 * (total (k+1) : ℝ) ≤ (evenOdd 0 (k+1)).1 ∧
        2/5 * (total (k+1) : ℝ) ≤ (evenOdd 0 (k+1)).2) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [r, total]
      norm_num [evenOdd]
    | succ k hk ih =>
      refine ⟨ih.2, ?_⟩
      have ht : (total (k+2) : ℝ) = 2 * total (k+1) + 2*((k:ℝ)+1) * total k := by
        rw [total]; push_cast; ring
      obtain ⟨⟨a, b⟩, c, d⟩ := ih
      have hk' : (0:ℝ) ≤ 2*((k:ℝ)+1) := by positivity
      rw [show k+1+1 = k+2 from rfl, r, ht]
      constructor <;> dsimp only <;>
        nlinarith [mul_le_mul_of_nonneg_left a hk', mul_le_mul_of_nonneg_left b hk']
  exact (key n hn).1

/-! ### Reduction of the window inequality to one estimate -/

/-- The analytic estimate to which the window inequality reduces: the two error integrals are
smaller than the guaranteed size of the main integral. It is proved in `ErrorBound.lean`
(`errorBound`). -/
def ErrorBound (n : ℕ) : Prop :=
  (∫ θ in (0:ℝ)..(π/2), sin θ * altM θ n) +
    (∫ θ in (π/(2*n))..(π/2), sin θ * allM θ n)
  < 3/4 * total n / ((n:ℝ)^4 * √n)

lemma main_lower (n i : ℕ) (hn : 161 ≤ n) (x : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 2*n) :
    3/4 * (total n : ℝ) / ((n:ℝ)^4 * √n) - (∫ θ in (π/(2*n))..(π/2), sin θ * allM θ n) ≤
      ∫ θ in (0:ℝ)..(π/2), sin θ * sin (x*θ) * sel i n θ := by
  have hnr : (161:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  set s : ℝ := √n with hs
  have hs2 : s^2 = n := by rw [hs, sq_sqrt hn0.le]
  have hs12 : (25/2 : ℝ) ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hn0.le]; linarith
  have hs0 : 0 < s := by linarith
  set w : ℝ := √6 with hw
  have hw2 : w^2 = 6 := by rw [hw, sq_sqrt (by norm_num)]
  have hw1 : (2449/1000 : ℝ) ≤ w := by
    rw [hw, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hw3 : w ≤ 245/100 := by
    rw [hw, Real.sqrt_le_left (by norm_num)]; norm_num
  set a : ℝ := w / (n*s) with ha
  set φ : ℝ := π/(2*n) with hφ
  have ha0 : 0 ≤ a := by positivity
  have hns : (2000:ℝ) ≤ n*s := by
    have := mul_le_mul hnr hs12 (by norm_num) hn0.le
    linarith only [this]
  have haa : a ≤ 245/200000 := by
    rw [ha, div_le_iff₀ (by positivity)]; linarith
  have haφ : a ≤ φ := by
    rw [ha, hφ, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := pi_gt_three
    have : w * 2 ≤ π * s := by nlinarith only [mul_le_mul h3.le hs12 (by norm_num) pi_pos.le, hw3]
    nlinarith only [mul_le_mul_of_nonneg_left this hn0.le]
  have hφ2 : φ ≤ π/2 := by
    rw [hφ, div_le_div_iff₀ (by positivity) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) pi_pos.le
  have hxa : x*a ≤ 2*w/s := by
    have h1 : x*a ≤ (2*n)*a := mul_le_mul_of_nonneg_right hx2 ha0
    have h2 : (2*(n:ℝ))*a = 2*w/s := by rw [ha]; field_simp
    linarith
  have hxa2 : x*a ≤ 2/5 := by
    refine hxa.trans ?_
    rw [div_le_iff₀ hs0]; linarith
  set f : ℝ → ℝ := fun θ => sin θ * sin (x*θ) * sel i n θ with hf
  have hcs := continuous_sel i n
  have hcf : Continuous f := by rw [hf]; fun_prop
  have hfi : ∀ u v : ℝ, IntervalIntegrable f MeasureTheory.volume u v :=
    fun u v => hcf.intervalIntegrable u v
  have hsplit : ∫ θ in (0:ℝ)..(π/2), f θ =
      (∫ θ in (0:ℝ)..a, f θ) + (∫ θ in a..φ, f θ) + ∫ θ in φ..(π/2), f θ := by
    rw [integral_add_adjacent_intervals (hfi _ _) (hfi _ _),
      integral_add_adjacent_intervals (hfi _ _) (hfi _ _)]
  have hsel : ∀ θ, 0 ≤ θ → θ ≤ φ → 0 ≤ sel i n θ ∧
      2/5 * (total n : ℝ) * (1 - θ^2*(n:ℝ)^3/6) ≤ sel i n θ := by
    intro θ h0 h
    have hN : (n:ℝ)*θ ≤ π/2 := by
      have := mul_le_mul_of_nonneg_left h hn0.le
      have e : (n:ℝ)*φ = π/2 := by rw [hφ]; field_simp
      linarith
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := evenOdd_lower θ h0 n hN n le_rfl
    obtain ⟨s1, s2⟩ := share n (by omega)
    have ht : (0:ℝ) ≤ 2/5 * total n := by positivity
    have go : ∀ v z : ℝ, 0 ≤ v → z * (1 - θ^2*(n:ℝ)^3/6) ≤ v → 2/5 * (total n : ℝ) ≤ z →
        2/5 * (total n : ℝ) * (1 - θ^2*(n:ℝ)^3/6) ≤ v := by
      intro v z hv h1 h2
      rcases le_total 0 (1 - θ^2*(n:ℝ)^3/6) with h3 | h3
      · exact (mul_le_mul_of_nonneg_right h2 h3).trans h1
      · exact (mul_nonpos_of_nonneg_of_nonpos ht h3).trans hv
    unfold sel
    split_ifs
    · exact ⟨a1, go _ _ a1 a2 s1⟩
    · exact ⟨b1, go _ _ b1 b2 s2⟩
  have hmid : 0 ≤ ∫ θ in a..φ, f θ := by
    refine integral_nonneg haφ fun θ hθ => ?_
    have h0 : 0 ≤ θ := ha0.trans hθ.1
    have hθ2 : θ ≤ π/2 := hθ.2.trans hφ2
    have h1 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
    have h2 : 0 ≤ sin (x*θ) := by
      refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) h0) ?_
      have h3 : x*θ ≤ (2*n)*φ := mul_le_mul hx2 hθ.2 h0 (by positivity)
      have e : (2*(n:ℝ))*φ = π := by rw [hφ]; field_simp
      linarith
    exact mul_nonneg (mul_nonneg h1 h2) (hsel θ h0 hθ.2).1
  have htail : -(∫ θ in φ..(π/2), sin θ * allM θ n) ≤ ∫ θ in φ..(π/2), f θ := by
    have hc := continuous_allM n
    rw [← intervalIntegral.integral_neg]
    refine integral_mono_on hφ2 ((by fun_prop : Continuous fun θ => -(sin θ * allM θ n))
      |>.intervalIntegrable _ _) (hfi _ _) fun θ hθ => ?_
    have h0 : 0 ≤ θ := (ha0.trans haφ).trans hθ.1
    have h1 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hθ.2, pi_pos])
    have h2 : |sin (x*θ) * sel i n θ| ≤ allM θ n := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sel_le _ _ _)
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 h1
    simp only [hf]
    linarith
  have hnear : 3/4 * (total n : ℝ) / ((n:ℝ)^4 * s) ≤ ∫ θ in (0:ℝ)..a, f θ := by
    set c : ℝ := 24/25 * x * (2/5 * total n) with hc
    set g : ℝ → ℝ := fun θ => c * (θ^2 - (n:ℝ)^3/6 * θ^4) with hg
    have hg' : ∫ θ in (0:ℝ)..a, g θ = c * (a^3/3 - (n:ℝ)^3/6 * (a^5/5)) := by
      simp only [hg]
      rw [intervalIntegral.integral_const_mul, integral_sub, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow]
      · norm_num
      · exact (by fun_prop : Continuous fun θ : ℝ => θ^2).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun θ : ℝ => (n:ℝ)^3/6 * θ^4).intervalIntegrable _ _
    have ha2 : (n:ℝ)^3/6 * a^2 = 1 := by
      rw [ha, div_pow, mul_pow, hs2, hw2]; field_simp
    have hval : c * (a^3/3 - (n:ℝ)^3/6 * (a^5/5)) = c * (2*a^3/15) := by
      have : (n:ℝ)^3/6 * (a^5/5) = a^3/5 := by
        linear_combination (a^3/5) * ha2
      rw [this]; ring
    have ha3 : a^3 = 6*w / ((n:ℝ)^4 * s) := by
      have e : (n*s)^3 = (n:ℝ)^4 * s := by
        rw [mul_pow, show s^3 = s^2 * s by ring, hs2]; ring
      rw [ha, div_pow, e, show w^3 = w^2 * w by ring, hw2]
    have hfinal : 3/4 * (total n : ℝ) / ((n:ℝ)^4 * s) ≤ c * (2*a^3/15) := by
      rw [ha3, hc]
      have e : 24/25 * x * (2/5 * (total n : ℝ)) * (2 * (6 * w / ((n:ℝ)^4 * s)) / 15) =
          (192/625 * x * w) * total n / ((n:ℝ)^4 * s) := by ring
      rw [e]
      gcongr
      have := mul_le_mul hx1 hw1 (by norm_num) (by linarith : (0:ℝ) ≤ x)
      linarith only [this]
    refine hfinal.trans ?_
    rw [← hval, ← hg']
    refine integral_mono_on ha0 ((by rw [hg]; fun_prop : Continuous g).intervalIntegrable _ _)
      (hfi _ _) fun θ hθ => ?_
    obtain ⟨h0, h1⟩ := hθ
    have hsθ := hsel θ h0 (h1.trans haφ)
    have hθa : θ ≤ 245/200000 := h1.trans haa
    have hxθ : x*θ ≤ 2/5 := (mul_le_mul_of_nonneg_left h1 (by linarith)).trans hxa2
    have hxθ0 : 0 ≤ x*θ := mul_nonneg (by linarith) h0
    have sin_low : ∀ y : ℝ, 0 ≤ y → y ≤ 2/5 → 97/100 * y ≤ sin y := by
      intro y hy0 hy1
      have h := Real.sin_ge_sub_cube hy0
      have h2 : y^2 ≤ (2/5)^2 := pow_le_pow_left₀ hy0 hy1 2
      have h3 := mul_le_mul_of_nonneg_left h2 hy0
      rw [show y^3 = y*y^2 by ring] at h
      linarith only [h, h3, hy0]
    have s1 : 99/100 * θ ≤ sin θ := by
      have h := Real.sin_ge_sub_cube h0
      have h2 : θ^2 ≤ (245/200000)^2 := pow_le_pow_left₀ h0 hθa 2
      have h3 := mul_le_mul_of_nonneg_left h2 h0
      rw [show θ^3 = θ*θ^2 by ring] at h
      linarith only [h, h3, h0]
    have s2 := sin_low (x*θ) hxθ0 hxθ
    have hL : 0 ≤ 1 - θ^2*(n:ℝ)^3/6 := by
      have h2 : θ^2 ≤ a^2 := pow_le_pow_left₀ h0 h1 2
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (n:ℝ)^3/6 by positivity)
      rw [ha2] at h3
      linarith
    have hprod : 24/25 * x * θ^2 ≤ sin θ * sin (x*θ) := by
      have h := mul_le_mul s1 s2 (by positivity) (le_trans (by positivity) s1)
      have : 0 ≤ x * θ^2 := mul_nonneg (by linarith) (sq_nonneg _)
      linear_combination h + (3/10000 : ℝ) * this
    have h := mul_le_mul hprod hsθ.2 (mul_nonneg (by positivity) hL)
      (le_trans (mul_nonneg (by positivity) (sq_nonneg θ)) hprod)
    simp only [hg, hf, hc]
    linear_combination h
  rw [hsplit]
  linarith

/-- The window inequality at rank `n ≥ 161` follows from the analytic estimate. -/
theorem windowIneq_of_errorBound (n : ℕ) (hn : 161 ≤ n) (h : ErrorBound n) : WindowIneq n := by
  intro p hp i hi
  unfold ErrorBound at h
  have hm := two_mid n
  by_cases hi0 : i < 0
  · have hc : coef n p i = 0 := by unfold coef; rw [ite_eq_left hi0]
    refine ⟨fun _ => by rw [hc]; exact Nat.zero_le _, fun h' => ?_⟩
    have : (0:ℤ) ≤ (n:ℤ)*(n-1) := by
      have : (1:ℤ) ≤ n := by omega
      exact mul_nonneg (by omega) (by omega)
    omega
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi0)
  rw [show (k:ℤ)+2 = ((k+2 : ℕ):ℤ) by push_cast; ring, coef_natCast, coef_natCast]
  rw [← hm] at hi ⊢
  have hd := coef_diff n p k hp
  obtain ⟨hlo, hhi⟩ := abs_le.mp hd
  set x : ℤ := (k:ℤ)+1-mid n with hx
  have hxa : |x| ≤ 2*n := by
    have : 2*((k:ℤ)+1) - 2*(mid n : ℤ) = 2*x := by rw [hx]; ring
    rw [this, abs_mul, abs_two] at hi
    omega
  obtain ⟨hx1, hx2⟩ := abs_le.mp hxa
  have hpi := pi_pos
  have half : ∀ y : ℤ, 1 ≤ y → y ≤ 2*n →
      (∫ θ in (0:ℝ)..(π/2), sin θ * altM θ n) <
        ∫ θ in (0:ℝ)..(π/2), sin θ * sin ((y:ℝ)*θ) * sel k n θ := by
    intro y y1 y2
    have := main_lower n k hn y (by exact_mod_cast y1) (by exact_mod_cast y2)
    linarith
  constructor
  · intro hlt
    have hneg : 1 ≤ -x := by omega
    have H := half (-x) hneg (by omega)
    have e : ∫ θ in (0:ℝ)..(π/2), sin θ * sin (((-x : ℤ):ℝ)*θ) * sel k n θ =
        -∫ θ in (0:ℝ)..(π/2), sin θ * sin ((x:ℝ)*θ) * sel k n θ := by
      rw [← intervalIntegral.integral_neg]
      refine integral_congr fun θ _ => ?_
      simp only [Int.cast_neg, neg_mul, sin_neg, mul_neg]
    rw [e] at H
    have : (0:ℝ) < π/2 * ((freq n p (k+2) : ℝ) - freq n p k) := by linarith
    have h3 := pos_of_mul_pos_right this (by positivity)
    exact_mod_cast (by linarith : (freq n p k : ℝ) ≤ freq n p (k+2))
  · intro hlt
    have hpos : 1 ≤ x := by omega
    have H := half x hpos hx2
    have h3 : π/2 * ((freq n p (k+2) : ℝ) - freq n p k) < 0 := by linarith
    have h4 : (freq n p (k+2) : ℝ) - freq n p k < 0 := by
      by_contra hc
      exact absurd h3 (not_lt.mpr (mul_nonneg (by positivity) (not_lt.mp hc)))
    exact_mod_cast (by linarith : (freq n p (k+2) : ℝ) ≤ freq n p k)

end DukesSignedInvolutions
