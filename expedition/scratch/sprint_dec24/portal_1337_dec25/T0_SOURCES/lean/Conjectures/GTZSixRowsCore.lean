import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The scalar core of the sharp six-vector bound

`a = sin (π / 5)`.  We rule out every system of three positive `2 × 2` blocks satisfying the
identities of a `6 × 6` hollow symmetric involution with no vanishing off-diagonal entry, a small
smallest entry, and no principal `3 × 3` block with least eigenvalue above `-a`.
-/

namespace GTZSixRows

open Real

/-- The constant `sin (π / 5)`. -/
noncomputable def aa : ℝ := Real.sin (π / 5)

lemma aa_sq : aa ^ 2 = (5 - √5) / 8 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold aa
  rw [Real.sin_sq, Real.cos_pi_div_five]
  linear_combination (-1 / 16 : ℝ) * h5

lemma aa_pos : 0 < aa := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [Real.pi_pos]

lemma aa_bounds : 0.58778 < aa ∧ aa < 0.58779 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg _
  have l : (2.236067 : ℝ) < √5 := by nlinarith
  have u : √5 < (2.236069 : ℝ) := by nlinarith
  have hs := aa_sq
  have hp := aa_pos
  constructor
  · nlinarith
  · nlinarith

/-- `rs = a (3 - 4 a²)`, the sine of `3π/5`. -/
noncomputable def rs : ℝ := aa * (3 - 4 * aa ^ 2)

/-- `cc = 1 - 2 a²`, the cosine of `2π/5`. -/
noncomputable def cc : ℝ := 1 - 2 * aa ^ 2

lemma sq_bounds : 0.345491 < aa ^ 2 ∧ aa ^ 2 < 0.345492 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg _
  have l : (2.236067 : ℝ) < √5 := by nlinarith
  have u : √5 < (2.236069 : ℝ) := by nlinarith
  rw [aa_sq]
  constructor <;> linarith

lemma cc_bounds : 0.309016 < cc ∧ cc < 0.309018 := by
  obtain ⟨h1, h2⟩ := sq_bounds
  unfold cc
  constructor <;> linarith

lemma rs_sq : rs ^ 2 = 1 - cc ^ 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have key : 16 * (aa ^ 2) ^ 2 - 20 * aa ^ 2 + 5 = 0 := by
    rw [aa_sq]; linear_combination (1 / 4 : ℝ) * h5
  unfold rs cc
  linear_combination (aa ^ 2) * key

lemma rs_bounds : 0.951 < rs ∧ rs < 0.952 := by
  obtain ⟨h1, h2⟩ := sq_bounds
  obtain ⟨h3, h4⟩ := aa_bounds
  have hm : 1.618 < 3 - 4 * aa ^ 2 := by linarith
  have hm' : 3 - 4 * aa ^ 2 < 1.6181 := by linarith
  unfold rs
  constructor <;> nlinarith

/-! ## The scalar inequality -/

lemma sqrt_chord {b q : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hq : 0 ≤ q) (hqb : q ≤ b) :
    1 - q / b * (1 - √(1 - b ^ 2)) ≤ √(1 - q ^ 2) := by
  have hs : √(1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ √(1 - b ^ 2) := Real.sqrt_nonneg _
  have ht0 : 0 ≤ q / b := div_nonneg hq hb.le
  have ht1 : q / b ≤ 1 := (div_le_one hb).2 hqb
  have htb : q / b * b = q := div_mul_cancel₀ q hb.ne'
  apply Real.le_sqrt_of_sq_le
  have h1 : (1 - q / b * (1 - √(1 - b ^ 2))) ^ 2 ≤ (1 - q / b) + q / b * √(1 - b ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sq_nonneg (1 - √(1 - b ^ 2)))]
  have h2 : q ^ 2 ≤ q / b * b ^ 2 := by
    have : q / b * b ^ 2 = q * b := by rw [sq, ← mul_assoc, htb]
    rw [this]; nlinarith
  rw [hs] at h1
  nlinarith

lemma multilinear_min {s A L t₁ t₂ t₃ R : ℝ}
    (h₁ : 0 ≤ t₁) (h₁' : t₁ ≤ 1) (h₂ : 0 ≤ t₂) (h₂' : t₂ ≤ 1) (h₃ : 0 ≤ t₃) (h₃' : t₃ ≤ 1)
    (f0 : R ≤ 1) (f1 : R ≤ s - L) (f2 : R ≤ s ^ 2 + A - 2 * L)
    (f3 : R ≤ s ^ 3 + 3 * A - 3 * L) :
    R ≤ (1 - t₁ * (1 - s)) * (1 - t₂ * (1 - s)) * (1 - t₃ * (1 - s))
      + A * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) - L * (t₁ + t₂ + t₃) := by
  have u₁ := sub_nonneg.2 h₁'
  have u₂ := sub_nonneg.2 h₂'
  have u₃ := sub_nonneg.2 h₃'
  have k0 := mul_nonneg (mul_nonneg (mul_nonneg u₁ u₂) u₃) (sub_nonneg.2 f0)
  have k1a := mul_nonneg (mul_nonneg (mul_nonneg h₁ u₂) u₃) (sub_nonneg.2 f1)
  have k1b := mul_nonneg (mul_nonneg (mul_nonneg u₁ h₂) u₃) (sub_nonneg.2 f1)
  have k1c := mul_nonneg (mul_nonneg (mul_nonneg u₁ u₂) h₃) (sub_nonneg.2 f1)
  have k2a := mul_nonneg (mul_nonneg (mul_nonneg h₁ h₂) u₃) (sub_nonneg.2 f2)
  have k2b := mul_nonneg (mul_nonneg (mul_nonneg h₁ u₂) h₃) (sub_nonneg.2 f2)
  have k2c := mul_nonneg (mul_nonneg (mul_nonneg u₁ h₂) h₃) (sub_nonneg.2 f2)
  have k3 := mul_nonneg (mul_nonneg (mul_nonneg h₁ h₂) h₃) (sub_nonneg.2 f3)
  linear_combination k0 + k1a + k1b + k1c + k2a + k2b + k2c + k3

set_option maxHeartbeats 1000000 in
-- several polynomial estimates
lemma scalar_bound {l q₁ q₂ q₃ : ℝ} (hl : 0 < l) (hl' : l < 0.114)
    (h₁ : 0 ≤ q₁) (h₁' : q₁ ≤ cc - 3 * l / 4) (h₂ : 0 ≤ q₂) (h₂' : q₂ ≤ cc - 3 * l / 4)
    (h₃ : 0 ≤ q₃) (h₃' : q₃ ≤ cc - 3 * l / 4) :
    rs ≤ √(1 - q₁ ^ 2) * √(1 - q₂ ^ 2) * √(1 - q₃ ^ 2)
      + aa * (q₁ * q₂ + q₁ * q₃ + q₂ * q₃) - l / 4 * (q₁ + q₂ + q₃) - l ^ 2 := by
  obtain ⟨ha, ha'⟩ := aa_bounds
  obtain ⟨hd, hd'⟩ := sq_bounds
  obtain ⟨hc, hc'⟩ := cc_bounds
  obtain ⟨hr, hr'⟩ := rs_bounds
  set b := cc - 3 * l / 4 with hbdef
  have hb : 0 < b := by rw [hbdef]; linarith
  have hb' : b ≤ 0.31 := by rw [hbdef]; linarith
  set s := √(1 - b ^ 2) with hsdef
  have hs : s ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by nlinarith only [hs, hs0, sq_nonneg b]
  have htb : ∀ q : ℝ, q = q / b * b := fun q => (div_mul_cancel₀ q hb.ne').symm
  have hc1 := sqrt_chord hb (by linarith) h₁ h₁'
  have hc2 := sqrt_chord hb (by linarith) h₂ h₂'
  have hc3 := sqrt_chord hb (by linarith) h₃ h₃'
  rw [← hsdef] at hc1 hc2 hc3
  have t01 : 0 ≤ q₁ / b := div_nonneg h₁ hb.le
  have t02 : 0 ≤ q₂ / b := div_nonneg h₂ hb.le
  have t03 : 0 ≤ q₃ / b := div_nonneg h₃ hb.le
  have t11 : q₁ / b ≤ 1 := (div_le_one hb).2 h₁'
  have t12 : q₂ / b ≤ 1 := (div_le_one hb).2 h₂'
  have t13 : q₃ / b ≤ 1 := (div_le_one hb).2 h₃'
  have pos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ 1 - t * (1 - s) := fun t ht ht' => by
    have := mul_le_mul_of_nonneg_right ht' (by linarith only [hs1] : 0 ≤ 1 - s)
    linarith only [this, hs0]
  have hprod : (1 - q₁ / b * (1 - s)) * (1 - q₂ / b * (1 - s)) * (1 - q₃ / b * (1 - s))
      ≤ √(1 - q₁ ^ 2) * √(1 - q₂ ^ 2) * √(1 - q₃ ^ 2) :=
    mul_le_mul (mul_le_mul hc1 hc2 (pos _ t02 t12) (Real.sqrt_nonneg _)) hc3 (pos _ t03 t13)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hm := multilinear_min (s := s) (A := aa * b ^ 2) (L := l * b / 4) (R := rs + l ^ 2)
    t01 t11 t02 t12 t03 t13 (by nlinarith) ?f1 ?f2 ?f3
  · have e1 : aa * b ^ 2 * (q₁ / b * (q₂ / b) + q₁ / b * (q₃ / b) + q₂ / b * (q₃ / b))
        = aa * (q₁ * q₂ + q₁ * q₃ + q₂ * q₃) := by
      field_simp
    have e2 : l * b / 4 * (q₁ / b + q₂ / b + q₃ / b) = l / 4 * (q₁ + q₂ + q₃) := by
      field_simp
    rw [e1, e2] at hm
    linarith
  case f1 =>
    have hrs := rs_sq
    have hsq : (rs + (l * b / 4 + l ^ 2)) ^ 2 ≤ s ^ 2 := by
      have hbc : b = cc - 3 * l / 4 := hbdef
      set μ := b / 4 + l with hμ
      have hμ0 : 0 ≤ μ := by rw [hμ]; linarith
      have hμ1 : μ ≤ 0.171 := by rw [hμ, hbc]; linarith
      have e : l * b / 4 + l ^ 2 = l * μ := by rw [hμ]; ring
      have es : s ^ 2 = rs ^ 2 + l * (3 / 2 * cc - 9 / 16 * l) := by
        rw [hs, hrs, hbc]; ring
      have key : 2 * rs * μ + l * μ ^ 2 ≤ 3 / 2 * cc - 9 / 16 * l := by
        have k1 : rs * μ ≤ 0.952 * 0.171 := mul_le_mul hr'.le hμ1 hμ0 (by norm_num)
        have k2 : l * μ ^ 2 ≤ 0.114 * 0.171 ^ 2 :=
          mul_le_mul hl'.le (pow_le_pow_left₀ hμ0 hμ1 2) (sq_nonneg _) (by norm_num)
        linarith only [k1, k2, hc, hl']
      rw [e, es]
      linear_combination mul_le_mul_of_nonneg_left key hl.le
    have h0 : 0 ≤ rs + (l * b / 4 + l ^ 2) := by
      have : 0 ≤ l * b := mul_nonneg hl.le hb.le
      linarith only [this, hr, sq_nonneg l]
    have := (pow_le_pow_iff_left₀ h0 hs0 two_ne_zero).1 hsq
    linarith
  case f2 =>
    rw [hs, hbdef]
    nlinarith only [hr', hc, hc', ha, hl, hl', mul_nonneg hl.le (sub_nonneg.2 hl'.le), sq_nonneg (cc - 3 * l / 4),
      mul_nonneg (sub_nonneg.2 ha.le) (sq_nonneg (cc - 3 * l / 4))]
  case f3 =>
    have hsl : 1 - 0.52 * b ^ 2 ≤ s := by
      apply Real.le_sqrt_of_sq_le
      have hb2 : b ^ 2 ≤ 0.0961 := (pow_le_pow_left₀ hb.le hb' 2).trans (by norm_num)
      nlinarith only [hb2, mul_le_mul_of_nonneg_left hb2 (sq_nonneg b), sq_nonneg b]
    have hb2 : b ^ 2 ≤ 0.0961 := (pow_le_pow_left₀ hb.le hb' 2).trans (by norm_num)
    have h3 : s ^ 3 = s * (1 - b ^ 2) := by rw [← hs]; ring
    have h4 : (1 - 0.52 * b ^ 2) * (1 - b ^ 2) ≤ s * (1 - b ^ 2) :=
      mul_le_mul_of_nonneg_right hsl (by linarith)
    have h5 : l * b ≤ 0.114 * 0.31 := mul_le_mul hl'.le hb' hb.le (by norm_num)
    have h6 : l ^ 2 ≤ 0.114 ^ 2 := pow_le_pow_left₀ hl.le hl'.le 2
    have h7 : 0.58778 * b ^ 2 ≤ aa * b ^ 2 := mul_le_mul_of_nonneg_right ha.le (sq_nonneg _)
    rw [h3]
    nlinarith only [h4, h5, h6, h7, hb2, hr', sq_nonneg (b ^ 2), sq_nonneg b]

lemma per_bound {k m p q r s : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (hp : m ≤ p) (hq : m ≤ q)
    (hr : m ≤ r) (hs : m ≤ s) (h0 : k ≤ p ∨ k ≤ r) (h1 : k ≤ q ∨ k ≤ s) :
    2 * k * m ≤ p * s + q * r := by
  have p0 := le_trans hm hp
  have q0 := le_trans hm hq
  have r0 := le_trans hm hr
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · linarith only [mul_le_mul h0 hs hm p0, mul_le_mul h1 hr hm q0]
  · nlinarith only [mul_le_mul h0 h1 hk p0, mul_le_mul hq hr hm q0, sq_nonneg (k - m)]
  · nlinarith only [mul_le_mul h0 h1 hk r0, mul_le_mul hp hs hm p0, sq_nonneg (k - m)]
  · linarith only [mul_le_mul h0 hq hm r0, mul_le_mul h1 hp hm (le_trans hm hs)]

/-! ## Block systems -/

/-- The data of a hollow symmetric involution of order six with no vanishing off-diagonal entry,
paired as `{0,1}, {2,3}, {4,5}` in absolute values: `ρ i` is the entry inside pair `i` and
`B i` is the block from pair `i` to pair `i + 1`. -/
structure Blocks where
  ρ : Fin 3 → ℝ
  B : Fin 3 → Fin 2 → Fin 2 → ℝ
  ρpos : ∀ i, 0 < ρ i
  Bpos : ∀ i s t, 0 < B i s t
  rowN : ∀ i s, ρ i ^ 2 + (B i s 0 ^ 2 + B i s 1 ^ 2)
    + (B (i + 2) 0 s ^ 2 + B (i + 2) 1 s ^ 2) = 1
  dot : ∀ i, B i 0 0 * B i 1 0 + B i 0 1 * B i 1 1
    = B (i + 2) 0 0 * B (i + 2) 0 1 + B (i + 2) 1 0 * B (i + 2) 1 1
  minor : ∀ i, ρ (i + 2) ^ 2 = ρ i ^ 2 * ρ (i + 1) ^ 2
    + (B i 0 0 * B i 1 1 - B i 0 1 * B i 1 0) ^ 2
    + 2 * ρ i * ρ (i + 1) * (B i 0 0 * B i 1 1 + B i 0 1 * B i 1 0)
  ρm : ∀ i, ρ i * (B i 0 0 * B i 1 0 + B i 0 1 * B i 1 1)
    = ρ (i + 1) * (B (i + 1) 0 0 * B (i + 1) 1 0 + B (i + 1) 0 1 * B (i + 1) 1 1)
  triS : ∀ i s, aa ^ 2 + 2 * (ρ (i + 1) * B i s 0 * B i s 1) / aa
    ≤ ρ (i + 1) ^ 2 + (B i s 0 ^ 2 + B i s 1 ^ 2)
  triP : ∀ i s, aa ^ 2 + 2 * (ρ (i + 2) * B (i + 2) 0 s * B (i + 2) 1 s) / aa
    ≤ ρ (i + 2) ^ 2 + (B (i + 2) 0 s ^ 2 + B (i + 2) 1 s ^ 2)
  tv : ∀ s t u, B 0 s t * B 1 t u * B 2 u s
    = B 0 (s + 1) (t + 1) * B 1 (t + 1) (u + 1) * B 2 (u + 1) (s + 1)
  tvT : ∀ s t u, aa ^ 2 + 2 * (B 0 s t * B 1 t u * B 2 u s) / aa
    ≤ B 0 s t ^ 2 + B 1 t u ^ 2 + B 2 u s ^ 2

namespace Blocks

/-- Exchange the two vertices inside each pair `i` for which `f i = 1`. -/
def flip (X : Blocks) (f : Fin 3 → Fin 2) : Blocks where
  ρ := X.ρ
  B i s t := X.B i (s + f i) (t + f (i + 1))
  ρpos := X.ρpos
  Bpos i s t := X.Bpos _ _ _
  rowN i s := by
    have e : i + 2 + 1 = i := by revert i; decide
    have h := X.rowN i (s + f i)
    simp only [e]
    generalize f (i + 1) = x, f (i + 2) = y, f i = z at *
    fin_cases x <;> fin_cases y <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, add_zero, zero_add,
        show (1 : Fin 2) + 1 = 0 from rfl] <;> linear_combination h
  dot i := by
    have e : i + 2 + 1 = i := by revert i; decide
    have h := X.dot i
    simp only [e]
    generalize f (i + 1) = x, f (i + 2) = y, f i = z at *
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, add_zero, zero_add,
        show (1 : Fin 2) + 1 = 0 from rfl] <;> linear_combination h
  minor i := by
    have h := X.minor i
    generalize f (i + 1) = x, f i = z at *
    fin_cases x <;> fin_cases z <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, add_zero, zero_add,
        show (1 : Fin 2) + 1 = 0 from rfl] <;> linear_combination h
  ρm i := by
    have h := X.ρm i
    generalize f (i + 1 + 1) = y, f (i + 1) = x, f i = z at *
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, add_zero, zero_add,
        show (1 : Fin 2) + 1 = 0 from rfl] <;> linear_combination h
  triS i s := by
    have h := X.triS i (s + f i)
    generalize f (i + 1) = x, f i = z at *
    fin_cases x <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, add_zero, zero_add,
        show (1 : Fin 2) + 1 = 0 from rfl]
    · exact h
    · refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ring
  triP i s := by
    have e : i + 2 + 1 = i := by revert i; decide
    have h := X.triP i (s + f i)
    simp only [e]
    generalize f (i + 2) = y, f i = z at *
    fin_cases y <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, add_zero, zero_add,
        show (1 : Fin 2) + 1 = 0 from rfl]
    · exact h
    · refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ring
  tv s t u := by
    have h := X.tv (s + f 0) (t + f 1) (u + f 2)
    simpa only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, add_right_comm] using h
  tvT s t u := X.tvT (s + f 0) (t + f 1) (u + f 2)

/-- Reverse the cyclic order of the pairs, exchanging pairs `1` and `2`. -/
def rev (X : Blocks) : Blocks where
  ρ i := X.ρ (-i)
  B i s t := X.B (2 - i) t s
  ρpos i := X.ρpos _
  Bpos i s t := X.Bpos _ _ _
  rowN i s := by
    have e1 : 2 - i = -i + 2 := by revert i; decide
    have e2 : 2 - (i + 2) = -i := by revert i; decide
    simp only [e1, e2]
    linear_combination X.rowN (-i) s
  dot i := by
    have e1 : 2 - i = -i + 2 := by revert i; decide
    have e2 : 2 - (i + 2) = -i := by revert i; decide
    simp only [e1, e2]
    linear_combination -(X.dot (-i))
  minor i := by
    have e1 : -(i + 2) = 2 - i + 2 := by revert i; decide
    have e2 : -i = 2 - i + 1 := by revert i; decide
    have e3 : -(i + 1) = 2 - i := by revert i; decide
    simp only [e1, e2, e3]
    linear_combination X.minor (2 - i)
  ρm i := by
    have e2 : -i = 2 - i + 1 := by revert i; decide
    have e3 : -(i + 1) = 2 - i := by revert i; decide
    have e4 : 2 - (i + 1) = 2 - i + 2 := by revert i; decide
    have h1 := X.dot (2 - i + 1)
    have h2 := X.dot (2 - i)
    have e5 : 2 - i + 1 + 2 = 2 - i := (by decide : ∀ j : Fin 3, 2 - j + 1 + 2 = 2 - j) i
    rw [e5] at h1
    have h3 := X.ρm (2 - i)
    have h4 := X.ρm (2 - i + 2)
    have e6 : 2 - i + 2 + 1 = 2 - i := (by decide : ∀ j : Fin 3, 2 - j + 2 + 1 = 2 - j) i
    rw [e6] at h4
    simp only [e2, e3, e4]
    linear_combination -(X.ρ (2 - i + 1)) * h1 + (X.ρ (2 - i)) * h2 - h3
  triS i s := by
    have e1 : 2 - i = -i + 2 := by revert i; decide
    have e3 : -(i + 1) = -i + 2 := by revert i; decide
    simp only [e1, e3]
    refine le_trans (le_of_eq ?_) ((X.triP (-i) s).trans (le_of_eq ?_)) <;> ring
  triP i s := by
    have e1 : 2 - (i + 2) = -i := by revert i; decide
    have e3 : -(i + 2) = -i + 1 := by revert i; decide
    simp only [e1, e3]
    exact X.triS (-i) s
  tv s t u := by
    have h := X.tv u t s
    change X.B 2 t s * X.B 1 u t * X.B 0 s u
      = X.B 2 (t + 1) (s + 1) * X.B 1 (u + 1) (t + 1) * X.B 0 (s + 1) (u + 1)
    have e : ∀ x : Fin 2, x + 1 + 1 = x := by decide
    have h' := X.tv (s + 1) (u + 1) (t + 1)
    have h'' := X.tv s u t
    simp only [e] at h'
    linear_combination h''
  tvT s t u := by
    change aa ^ 2 + 2 * (X.B 2 t s * X.B 1 u t * X.B 0 s u) / aa
      ≤ X.B 2 t s ^ 2 + X.B 1 u t ^ 2 + X.B 0 s u ^ 2
    refine le_trans (le_of_eq ?_) ((X.tvT s u t).trans (le_of_eq ?_)) <;> ring

variable (X : Blocks)

/-- Squared inner entry of a pair. -/
def z (i : Fin 3) : ℝ := X.ρ i ^ 2
/-- Squared Frobenius norm of a block. -/
def A (i : Fin 3) : ℝ := X.B i 0 0 ^ 2 + X.B i 0 1 ^ 2 + X.B i 1 0 ^ 2 + X.B i 1 1 ^ 2
/-- Twice the determinant of a block. -/
def D (i : Fin 3) : ℝ := 2 * (X.B i 0 0 * X.B i 1 1 - X.B i 0 1 * X.B i 1 0)
/-- The common dot product of the two rows. -/
def m (i : Fin 3) : ℝ := X.B i 0 0 * X.B i 1 0 + X.B i 0 1 * X.B i 1 1
/-- Difference of the squared row norms of a block. -/
def x (i : Fin 3) : ℝ := X.B i 0 0 ^ 2 + X.B i 0 1 ^ 2 - X.B i 1 0 ^ 2 - X.B i 1 1 ^ 2

lemma m_pos (i : Fin 3) : 0 < X.m i :=
  add_pos (mul_pos (X.Bpos _ _ _) (X.Bpos _ _ _)) (mul_pos (X.Bpos _ _ _) (X.Bpos _ _ _))

lemma A_eq (i : Fin 3) : X.A i = 1 - X.z i - X.z (i + 1) + X.z (i + 2) := by
  have e1 : i + 1 + 2 = i := by revert i; decide
  have e2 : i + 2 + 2 = i + 1 := by revert i; decide
  have h1 := X.rowN i 0
  have h2 := X.rowN i 1
  have h3 := X.rowN (i + 1) 0
  have h4 := X.rowN (i + 1) 1
  have h5 := X.rowN (i + 2) 0
  have h6 := X.rowN (i + 2) 1
  rw [e1] at h3 h4
  rw [e2] at h5 h6
  unfold A z
  linear_combination (h1 + h2 + h3 + h4 - h5 - h6) / 2

/-- The column difference of the block `i` is minus the row difference of block `i + 1`. -/
lemma col_diff (i : Fin 3) :
    X.B i 0 0 ^ 2 + X.B i 1 0 ^ 2 - X.B i 0 1 ^ 2 - X.B i 1 1 ^ 2 = -X.x (i + 1) := by
  have e1 : i + 1 + 2 = i := by revert i; decide
  have h3 := X.rowN (i + 1) 0
  have h4 := X.rowN (i + 1) 1
  rw [e1] at h3 h4
  unfold x
  linear_combination h3 - h4

lemma m_col (i : Fin 3) :
    X.m (i + 1) = X.B i 0 0 * X.B i 0 1 + X.B i 1 0 * X.B i 1 1 := by
  have e1 : i + 1 + 2 = i := by revert i; decide
  have h := X.dot (i + 1)
  rw [e1] at h
  exact h

/-- The squared difference of the two squared singular values, common to the three blocks. -/
def T2 (i : Fin 3) : ℝ := X.x i ^ 2 + 4 * X.m i ^ 2

lemma T2_row (i : Fin 3) : X.T2 i = X.A i ^ 2 - X.D i ^ 2 := by
  unfold T2 x m A D; ring

lemma T2_col (i : Fin 3) : X.T2 (i + 1) = X.A i ^ 2 - X.D i ^ 2 := by
  have h1 := X.col_diff i
  have h2 := X.m_col i
  have h3 : X.x (i + 1) = -(X.B i 0 0 ^ 2 + X.B i 1 0 ^ 2 - X.B i 0 1 ^ 2 - X.B i 1 1 ^ 2) := by
    linear_combination h1
  unfold T2 A D
  rw [h2, h3]; ring

lemma T2_const (i : Fin 3) : X.T2 i = X.T2 0 := by
  have h01 : X.T2 1 = X.T2 0 := by
    have := X.T2_col 0
    rw [← X.T2_row 0] at this
    exact this
  have h12 : X.T2 2 = X.T2 1 := by
    have := X.T2_col 1
    rw [← X.T2_row 1] at this
    exact this
  fin_cases i
  · rfl
  · exact h01
  · exact h12.trans h01

lemma ρm_const (i : Fin 3) : X.ρ i * X.m i = X.ρ 0 * X.m 0 := by
  have h0 : X.ρ 0 * X.m 0 = X.ρ 1 * X.m 1 := X.ρm 0
  have h1 : X.ρ 1 * X.m 1 = X.ρ 2 * X.m 2 := X.ρm 1
  fin_cases i
  · rfl
  · exact h0.symm
  · exact (h0.trans h1).symm

set_option maxHeartbeats 2000000 in
-- one long chain of numerical estimates
theorem false_of_oriented (hx : ∀ i, 0 ≤ X.x i) (hsmall : X.ρ 0 < 0.114)
    (hmin : ∀ i s t, X.ρ 0 ≤ X.B i s t) (h12 : X.ρ 1 ≤ X.ρ 2) : False := by
  obtain ⟨ha, ha'⟩ := aa_bounds
  obtain ⟨hd, hd'⟩ := sq_bounds
  obtain ⟨hc, hc'⟩ := cc_bounds
  obtain ⟨hr, hr'⟩ := rs_bounds
  have ha0 := aa_pos
  have hρ0 := X.ρpos 0
  have hρ1 := X.ρpos 1
  have hρ2 := X.ρpos 2
  have z0 : 0 ≤ X.z 0 := sq_nonneg _
  have z1 : 0 ≤ X.z 1 := sq_nonneg _
  have z2 : 0 ≤ X.z 2 := sq_nonneg _
  have z0s : X.z 0 < 0.013 := by
    unfold z; nlinarith only [hsmall, hρ0]
  have z12 : X.z 1 ≤ X.z 2 := pow_le_pow_left₀ hρ1.le h12 2
  have z12' : X.z 1 ≤ X.ρ 1 * X.ρ 2 := by
    unfold z; rw [sq]; exact mul_le_mul_of_nonneg_left h12 hρ1.le
  -- row and column masses
  have massS : ∀ i s, aa ^ 2 - X.z (i + 1) ≤ X.B i s 0 ^ 2 + X.B i s 1 ^ 2 := by
    intro i s
    have h := X.triS i s
    have : 0 ≤ 2 * (X.ρ (i + 1) * X.B i s 0 * X.B i s 1) / aa := by
      have := X.ρpos (i + 1)
      have := X.Bpos i s 0
      have := X.Bpos i s 1
      positivity
    unfold z; linarith
  have massP : ∀ i s, aa ^ 2 - X.z (i + 2)
      ≤ X.B (i + 2) 0 s ^ 2 + X.B (i + 2) 1 s ^ 2 := by
    intro i s
    have h := X.triP i s
    have : 0 ≤ 2 * (X.ρ (i + 2) * X.B (i + 2) 0 s * X.B (i + 2) 1 s) / aa := by
      have := X.ρpos (i + 2)
      have := X.Bpos (i + 2) 0 s
      have := X.Bpos (i + 2) 1 s
      positivity
    unfold z; linarith
  -- the second pair's inner entry is small
  have prod12 : X.ρ 1 * X.ρ 2 ≤ X.ρ 0 := by
    have hmin1 := X.minor 1
    simp only [show (1 : Fin 3) + 2 = 0 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at hmin1
    set P := X.B 1 0 0 * X.B 1 1 1 + X.B 1 0 1 * X.B 1 1 0 with hP
    have hper : 2 * (X.ρ 1 * X.ρ 2) * P ≤ X.ρ 0 ^ 2 := by
      have := sq_nonneg (X.ρ 1 * X.ρ 2)
      have := sq_nonneg (X.B 1 0 0 * X.B 1 1 1 - X.B 1 0 1 * X.B 1 1 0)
      nlinarith only [hmin1, this, ‹0 ≤ (X.ρ 1 * X.ρ 2) ^ 2›]
    have hP' : ∀ k : ℝ, 0 ≤ k → (∀ s, k ^ 2 ≤ (X.B 1 0 s ^ 2 + X.B 1 1 s ^ 2) / 2) →
        2 * k * X.ρ 0 ≤ P := by
      intro k hk h
      have big : ∀ s, k ≤ X.B 1 0 s ∨ k ≤ X.B 1 1 s := by
        intro s
        by_contra hcon
        push Not at hcon
        have h1 := pow_lt_pow_left₀ hcon.1 (X.Bpos 1 0 s).le two_ne_zero
        have h2 := pow_lt_pow_left₀ hcon.2 (X.Bpos 1 1 s).le two_ne_zero
        linarith [h s]
      rw [hP]
      exact per_bound hk hρ0.le (hmin 1 0 0) (hmin 1 0 1) (hmin 1 1 0) (hmin 1 1 1)
        (big 0) (big 1)
    have hcol : ∀ s, aa ^ 2 - X.z 1 ≤ X.B 1 0 s ^ 2 + X.B 1 1 s ^ 2 := fun s => massP 2 s
    have step : ∀ k : ℝ, 0 ≤ k → k ^ 2 ≤ (aa ^ 2 - X.z 1) / 2 →
        4 * k * (X.ρ 1 * X.ρ 2) ≤ X.ρ 0 := by
      intro k hk hk2
      have h1 := hP' k hk (fun s => by linarith [hcol s])
      have h2 : 2 * (X.ρ 1 * X.ρ 2) * (2 * k * X.ρ 0) ≤ X.ρ 0 ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) hper
      have h3 : (4 * k * (X.ρ 1 * X.ρ 2)) * X.ρ 0 ≤ X.ρ 0 * X.ρ 0 := by
        linear_combination h2
      exact le_of_mul_le_mul_right h3 hρ0
    have q14 : X.ρ 1 * X.ρ 2 ≤ 1 / 4 := by
      have h1 : 2 * X.ρ 0 * X.ρ 0 ≤ P := by
        have m1 := mul_le_mul (hmin 1 0 0) (hmin 1 1 1) hρ0.le (X.Bpos 1 0 0).le
        have m2 := mul_le_mul (hmin 1 0 1) (hmin 1 1 0) hρ0.le (X.Bpos 1 0 1).le
        linarith
      have h2 : 2 * (X.ρ 1 * X.ρ 2) * (2 * X.ρ 0 * X.ρ 0) ≤ X.ρ 0 ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) hper
      have h3 : (4 * (X.ρ 1 * X.ρ 2)) * X.ρ 0 ^ 2 ≤ 1 * X.ρ 0 ^ 2 := by linear_combination h2
      have := le_of_mul_le_mul_right h3 (by positivity)
      linarith
    have s1 := step 0.21 (by norm_num) (by norm_num; linarith only [q14, hd, z12', hmin 1 0 0, hsmall, show X.z 1 ≤ 0.25 by linarith only [q14, z12']])
    have q2 : X.ρ 1 * X.ρ 2 ≤ 0.14 := by linarith
    have s2 := step 0.3 (by norm_num) (by norm_num; linarith only [hd, show X.z 1 ≤ 0.14 by linarith only [q2, z12']])
    linarith only [s2, mul_nonneg hρ1.le hρ2.le]
  have z1s : X.z 1 < 0.114 := by linarith
  have A1le : X.A 1 = 1 - X.z 1 - X.z 2 + X.z 0 := X.A_eq 1
  have A2le : X.A 2 = 1 - X.z 2 - X.z 0 + X.z 1 := X.A_eq 2
  have A0le : X.A 0 = 1 - X.z 0 - X.z 1 + X.z 2 := X.A_eq 0
  have D1s : X.D 1 ^ 2 ≤ 4 * X.z 0 := by
    have hmin1 := X.minor 1
    simp only [show (1 : Fin 3) + 2 = 0 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at hmin1
    unfold D z
    have h1 := X.Bpos 1 0 0
    have h2 := X.Bpos 1 0 1
    have h3 := X.Bpos 1 1 0
    have h4 := X.Bpos 1 1 1
    have : 0 ≤ 2 * X.ρ 1 * X.ρ 2 * (X.B 1 0 0 * X.B 1 1 1 + X.B 1 0 1 * X.B 1 1 0) := by
      positivity
    nlinarith only [hmin1, this, sq_nonneg (X.ρ 1 * X.ρ 2)]
  -- the second block
  have cd1 := X.col_diff 1
  simp only [show (1 : Fin 3) + 1 = 2 from rfl] at cd1
  have col0 := massP 2 0
  have col1 := massP 2 1
  have row0 := massS 2 0
  have row1 := massS 2 1
  simp only [show (2 : Fin 3) + 2 = 1 from rfl] at col0 col1
  simp only [show (2 : Fin 3) + 1 = 0 from rfl] at row0 row1
  have hx2a : X.x 2 ≤ X.A 1 - 2 * (aa ^ 2 - X.z 1) := by
    unfold A; linarith
  have x2n := hx 2
  have hx2b : X.x 2 ≤ cc + X.z 0 + X.z 1 - X.z 2 := by
    have c0 := massS 1 0
    have c1 := massS 1 1
    have r0 := massP 0 0
    have r1 := massP 0 1
    simp only [show (1 : Fin 3) + 1 = 2 from rfl] at c0 c1
    simp only [show (0 : Fin 3) + 2 = 2 from rfl] at r0 r1
    have n0 := X.rowN 2 0
    have n1 := X.rowN 2 1
    simp only [show (2 : Fin 3) + 2 = 1 from rfl] at n0 n1
    have hz0 := massS 2 0
    have hz1 := massS 2 1
    simp only [show (2 : Fin 3) + 1 = 0 from rfl] at hz0 hz1
    have cd2 := X.col_diff 1
    simp only [show (1 : Fin 3) + 1 = 2 from rfl] at cd2
    have e2 : X.z 2 = X.ρ 2 ^ 2 := rfl
    unfold cc
    have cm : aa ^ 2 - X.z 1 ≤ X.B 1 0 0 ^ 2 + X.B 1 1 0 ^ 2 := massP 2 0
    linarith
  have z2le1 : X.z 2 ≤ 1 := by
    have h := X.rowN 2 0
    unfold z
    nlinarith only [h, sq_nonneg (X.B 2 0 0), sq_nonneg (X.B 2 0 1),
      sq_nonneg (X.B (2 + 2) 0 0), sq_nonneg (X.B (2 + 2) 1 0)]
  have m20 : X.ρ 2 * X.m 2 = X.ρ 0 * X.m 0 := X.ρm_const 2
  have two_m0 : 2 * X.m 0 ≤ X.A 2 := by
    have h := X.m_col 2
    simp only [show (2 : Fin 3) + 1 = 0 from rfl] at h
    rw [h]
    unfold A
    nlinarith only [sq_nonneg (X.B 2 0 0 - X.B 2 0 1), sq_nonneg (X.B 2 1 0 - X.B 2 1 1)]
  have A2le1 : X.A 2 ≤ 1 := by linarith
  have ρm2 : 2 * (X.ρ 2 * X.m 2) ≤ X.ρ 0 := by
    rw [m20]
    linarith only [mul_le_mul_of_nonneg_left (le_trans two_m0 A2le1) hρ0.le]
  have T2_2 : X.T2 2 = X.A 1 ^ 2 - X.D 1 ^ 2 := X.T2_col 1
  have m2eq : 4 * X.m 2 ^ 2 = X.A 1 ^ 2 - X.D 1 ^ 2 - X.x 2 ^ 2 := by
    unfold T2 at T2_2; linarith
  have z3bound : ∀ h : ℝ, h ≤ 0.082 → X.z 2 ≤ h → ∀ w : ℝ, 0 < w →
      w ≤ (1 - 2 * h) ^ 2 - 0.323 ^ 2 - 0.052 → X.z 2 * w ≤ X.ρ 0 ^ 2 := by
    intro h hh hz w hw hwle
    have hx3 : X.x 2 ≤ 0.323 := by linarith
    have hA : 1 - 2 * h ≤ X.A 1 := by linarith
    have hsq : (1 - 2 * h) ^ 2 ≤ X.A 1 ^ 2 := pow_le_pow_left₀ (by linarith) hA 2
    have hx3' : X.x 2 ^ 2 ≤ 0.323 ^ 2 := pow_le_pow_left₀ x2n hx3 2
    have hw4 : w ≤ 4 * X.m 2 ^ 2 := by linarith
    have h1 : (2 * (X.ρ 2 * X.m 2)) ^ 2 ≤ X.ρ 0 ^ 2 :=
      pow_le_pow_left₀ (by have := X.m_pos 2; positivity) ρm2 2
    have h2 : X.z 2 * w ≤ X.z 2 * (4 * X.m 2 ^ 2) := mul_le_mul_of_nonneg_left hw4 z2
    have h3 : X.z 2 * (4 * X.m 2 ^ 2) = (2 * (X.ρ 2 * X.m 2)) ^ 2 := by unfold z; ring
    linarith
  have z2a : X.z 2 < 0.082 := by
    have hx3 : X.x 2 ≤ 0.437 := by linarith
    have hA : 0.69 - 0.228 ≤ X.A 1 - X.x 2 := by linarith
    have hA' : 0.462 ≤ X.A 1 + X.x 2 := by linarith
    have hprod : 0.462 * 0.462 ≤ (X.A 1 - X.x 2) * (X.A 1 + X.x 2) :=
      mul_le_mul (by linarith) hA' (by norm_num) (by linarith)
    have hm4 : 0.16 ≤ 4 * X.m 2 ^ 2 := by linarith only [hprod, D1s, z0s, m2eq]
    have hm : 0.2 ≤ X.m 2 := by
      have := X.m_pos 2
      nlinarith only [this, hm4]
    have : X.ρ 2 ≤ 0.286 := by nlinarith only [ρm2, hm, hsmall, hρ2]
    unfold z; nlinarith only [this, hρ2]
  have ρ0sq : X.ρ 0 ^ 2 < 0.013 := z0s
  have z2b : X.z 2 < 0.025 := by
    have := z3bound 0.082 le_rfl z2a.le 0.54 (by norm_num) (by norm_num)
    linarith only [this, ρ0sq]
  have z2c : X.z 2 < 0.018 := by
    have := z3bound 0.025 (by norm_num) z2b.le 0.74 (by norm_num) (by norm_num)
    linarith only [this, ρ0sq]
  -- the common difference of squared singular values
  have T2low : 0.877 ≤ X.T2 0 := by
    rw [← X.T2_const 2, T2_2]
    have hA : 0.964 ≤ X.A 1 := by linarith only [A1le, z12, z2c, z0]
    have hA2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.964) hA 2
    norm_num at hA2
    linarith only [hA2, D1s, z0s]
  set T := √(X.T2 0) with hT
  have hT2 : T ^ 2 = X.T2 0 := Real.sq_sqrt (by linarith)
  have T0 : 0 ≤ T := Real.sqrt_nonneg _
  have Tlow : 0.936 ≤ T := by
    apply Real.le_sqrt_of_sq_le; linarith
  have Tpos : 0 < T := by linarith
  have TT : ∀ i, X.x i ^ 2 + 4 * X.m i ^ 2 = T ^ 2 := by
    intro i
    rw [hT2, ← X.T2_const i]; rfl
  set q : Fin 3 → ℝ := fun i => X.x i / T with hqdef
  set r : Fin 3 → ℝ := fun i => 2 * X.m i / T with hrdef
  have qT : ∀ i, X.x i = q i * T := fun i => (div_mul_cancel₀ _ Tpos.ne').symm
  have mT : ∀ i, X.m i = r i * T / 2 := fun i => by
    simp only [hrdef]; field_simp
  have q0 : ∀ i, 0 ≤ q i := fun i => div_nonneg (hx i) T0
  have rpos : ∀ i, 0 < r i := fun i => div_pos (by have := X.m_pos i; positivity) Tpos
  have qr : ∀ i, q i ^ 2 + r i ^ 2 = 1 := by
    intro i
    have h := TT i
    rw [qT i, mT i] at h
    have : (q i ^ 2 + r i ^ 2) * T ^ 2 = 1 * T ^ 2 := by linear_combination h
    exact mul_right_cancel₀ (pow_ne_zero 2 Tpos.ne') this
  set l := X.ρ 0 * r 0 with hldef
  have lam : ∀ i, X.ρ i * r i = l := by
    intro i
    have h := X.ρm_const i
    rw [mT i, mT 0] at h
    have : (X.ρ i * r i) * T = (X.ρ 0 * r 0) * T := by linear_combination 2 * h
    exact mul_right_cancel₀ Tpos.ne' this
  have lpos : 0 < l := mul_pos hρ0 (rpos 0)
  have r1 : ∀ i, r i ≤ 1 := fun i => by nlinarith only [qr i, rpos i, sq_nonneg (q i)]
  have lρ : l ≤ X.ρ 0 := by
    have := mul_le_mul_of_nonneg_left (r1 0) hρ0.le
    linarith
  have ls : l < 0.114 := by linarith
  set b : Fin 3 → ℝ := fun i => q i / r i with hbdef
  have br : ∀ i, q i = b i * r i := fun i => (div_mul_cancel₀ _ (rpos i).ne').symm
  have b0 : ∀ i, 0 ≤ b i := fun i => div_nonneg (q0 i) (rpos i).le
  have zb : ∀ i, X.z i = l ^ 2 * (1 + b i ^ 2) := by
    intro i
    have h : (b i ^ 2 + 1) * r i ^ 2 = 1 := by
      have := qr i; rw [br i] at this; linear_combination this
    rw [← lam i]; unfold z
    linear_combination -(X.ρ i ^ 2) * h
  have zle : ∀ i, X.z i < 0.114 := fun i => by
    fin_cases i
    · exact lt_trans z0s (by norm_num)
    · exact z1s
    · exact lt_trans z2c (by norm_num)
  -- first bounds on q and b
  have qfirst : ∀ i, q i < 0.370 := by
    intro i
    have hx' : X.x i ≤ 0.346 := by
      have h1 := massS i 1
      have h2 := massP i 1
      have h3 := X.rowN i 0
      have h4 := massS i 0
      have h5 := massP i 0
      have h6 := X.rowN i 1
      have hz : X.z i = X.ρ i ^ 2 := rfl
      have zsum : X.z (i + 1) + X.z (i + 2) - X.z i ≤ 0.036 := by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, zero_add]; linarith
        · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 3) + 1 = 2 from rfl,
            show (1 : Fin 3) + 2 = 0 from rfl]; linarith
        · simp only [Fin.reduceFinMk, show (2 : Fin 3) + 1 = 0 from rfl,
            show (2 : Fin 3) + 2 = 1 from rfl]; linarith
      unfold cc at hc'
      unfold x
      linarith
    rw [show q i = X.x i / T from rfl, div_lt_iff₀ Tpos]
    linarith
  have bfirst : ∀ i, b i < 0.4 := by
    intro i
    have hq := qfirst i
    have h := qr i
    have hr9 : 0.925 ≤ r i := by nlinarith only [h, hq, rpos i, q0 i]
    rw [show b i = q i / r i from rfl, div_lt_iff₀ (rpos i)]
    linarith
  have zl : ∀ i, l ^ 2 ≤ X.z i ∧ X.z i ≤ 1.16 * l ^ 2 := by
    intro i
    have hb2 : b i ^ 2 ≤ 0.16 := by nlinarith only [bfirst i, b0 i]
    rw [zb i]
    constructor
    · nlinarith only [mul_nonneg (sq_nonneg l) (sq_nonneg (b i))]
    · linarith only [mul_le_mul_of_nonneg_left hb2 (sq_nonneg l)]
  have l2 : l ^ 2 < 0.013 := by nlinarith only [lρ, lpos, ρ0sq]
  -- the completed square
  have H5 : ∀ i, (X.B i 0 0 ^ 2 + X.B i 1 1 ^ 2 - X.B i 0 1 ^ 2 - X.B i 1 0 ^ 2)
        = -X.A i * q i * q (i + 1) + X.D i * r i * r (i + 1) ∧
      2 * (X.B i 0 0 * X.B i 1 1 + X.B i 0 1 * X.B i 1 0)
        = X.A i * r i * r (i + 1) - X.D i * q i * q (i + 1) := by
    intro i
    have h1 := X.col_diff i
    have h2 := X.m_col i
    have e1 : T ^ 2 = X.x i ^ 2 + 4 * X.m i ^ 2 := (TT i).symm
    have e2 : T ^ 2 = X.x (i + 1) ^ 2 + 4 * X.m (i + 1) ^ 2 := (TT (i + 1)).symm
    have hxj : X.x (i + 1)
        = -(X.B i 0 0 ^ 2 + X.B i 1 0 ^ 2 - X.B i 0 1 ^ 2 - X.B i 1 1 ^ 2) := by
      linear_combination h1
    have k1 : (X.B i 0 0 ^ 2 + X.B i 1 1 ^ 2 - X.B i 0 1 ^ 2 - X.B i 1 0 ^ 2) * T ^ 2
        = -X.A i * X.x i * X.x (i + 1) + 4 * X.D i * X.m i * X.m (i + 1) := by
      have eT : T ^ 2 = X.A i ^ 2 - X.D i ^ 2 := e1.trans (X.T2_row i)
      rw [eT, hxj, h2]; unfold A D x m; ring
    have k2 : 2 * (X.B i 0 0 * X.B i 1 1 + X.B i 0 1 * X.B i 1 0) * T ^ 2
        = 4 * X.A i * X.m i * X.m (i + 1) - X.D i * X.x i * X.x (i + 1) := by
      have eT : T ^ 2 = X.A i ^ 2 - X.D i ^ 2 := e1.trans (X.T2_row i)
      rw [eT, hxj, h2]; unfold A D x m; ring
    rw [qT i, qT (i + 1), mT i, mT (i + 1)] at k1 k2
    constructor
    · exact mul_right_cancel₀ (pow_ne_zero 2 Tpos.ne') (by linear_combination k1)
    · exact mul_right_cancel₀ (pow_ne_zero 2 Tpos.ne') (by linear_combination k2)
  have sq6 : ∀ i, (X.D i / 2 - l ^ 2 * b i * b (i + 1)) ^ 2
      = l ^ 2 * (1 - l ^ 2) * b (i + 2) ^ 2 := by
    intro i
    have h := X.minor i
    have hP := (H5 i).2
    have hA := X.A_eq i
    have hD : (X.B i 0 0 * X.B i 1 1 - X.B i 0 1 * X.B i 1 0) = X.D i / 2 := by
      unfold D; ring
    rw [hD] at h
    have k : 2 * X.ρ i * X.ρ (i + 1) * (X.B i 0 0 * X.B i 1 1 + X.B i 0 1 * X.B i 1 0)
        = l ^ 2 * X.A i - X.D i * l ^ 2 * b i * b (i + 1) := by
      have e1 := lam i
      have e2 := lam (i + 1)
      rw [br i, br (i + 1)] at hP
      linear_combination (X.ρ i * X.ρ (i + 1)) * hP
        + (X.A i - X.D i * b i * b (i + 1)) * (X.ρ (i + 1) * r (i + 1) * e1 + l * e2)
    have hz : ∀ j, X.ρ j ^ 2 = l ^ 2 * (1 + b j ^ 2) := zb
    rw [k, hA] at h
    unfold z at h
    rw [hz i, hz (i + 1), hz (i + 2)] at h
    linear_combination -h
  have Dabs : ∀ i, |X.D i| ≤ 2 * l * b (i + 2) + 2 * l ^ 2 * b i * b (i + 1) := by
    intro i
    have h := sq6 i
    have hb2 := b0 (i + 2)
    have h1 : (X.D i / 2 - l ^ 2 * b i * b (i + 1)) ^ 2 ≤ (l * b (i + 2)) ^ 2 := by
      rw [h]
      linear_combination mul_nonneg (sq_nonneg (l ^ 2)) (sq_nonneg (b (i + 2)))
    have h2 := abs_le_of_sq_le_sq h1 (mul_nonneg lpos.le hb2)
    rw [abs_le] at h2 ⊢
    have := mul_nonneg (mul_nonneg (sq_nonneg l) (b0 i)) (b0 (i + 1))
    constructor <;> linarith [h2.1, h2.2]
  have Dsmall : ∀ i, |X.D i| ≤ 0.84 * l := by
    intro i
    refine le_trans (Dabs i) ?_
    have h1 : l * b (i + 2) ≤ l * 0.4 := mul_le_mul_of_nonneg_left (bfirst _).le lpos.le
    have h2 : b i * b (i + 1) ≤ 0.4 * 0.4 :=
      mul_le_mul (bfirst _).le (bfirst _).le (b0 _) (by norm_num)
    have h3 : l * (b i * b (i + 1)) ≤ 0.114 * (0.4 * 0.4) :=
      mul_le_mul ls.le h2 (mul_nonneg (b0 _) (b0 _)) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 lpos.le
    linarith only [h1, h4, lpos]
  -- refined bounds
  have tA : ∀ i, X.A i = 1 - (X.z i + X.z (i + 1) - X.z (i + 2)) := fun i => by
    rw [X.A_eq i]; ring
  have tpos : ∀ i, 0 < X.z i + X.z (i + 1) - X.z (i + 2)
      ∧ X.z i + X.z (i + 1) - X.z (i + 2) ≤ 1.32 * l ^ 2 := by
    intro i
    have h1 := zl i
    have h2 := zl (i + 1)
    have h3 := zl (i + 2)
    have : 0 < l ^ 2 := by positivity
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have Tref : 1 - 1.7 * l ^ 2 ≤ T := by
    have h := tpos 0
    have hA := tA 0
    have hD := Dsmall 0
    have hD2 : X.D 0 ^ 2 ≤ (0.84 * l) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have eT : T ^ 2 = X.A 0 ^ 2 - X.D 0 ^ 2 := hT2.trans (X.T2_row 0)
    have hAlow : 1 - 1.32 * l ^ 2 ≤ X.A 0 := by linarith
    have hAsq := pow_le_pow_left₀ (by linarith only [l2] : (0:ℝ) ≤ 1 - 1.32 * l ^ 2) hAlow 2
    have key : (1 - 1.7 * l ^ 2) ^ 2 ≤ T ^ 2 := by
      nlinarith only [eT, hAsq, hD2, mul_le_mul_of_nonneg_left l2.le (sq_nonneg l), sq_nonneg l]
    exact (pow_le_pow_iff_left₀ (by linarith only [l2]) T0 two_ne_zero).1 key
  have T977 : 0.977 ≤ T := by linarith
  have xbound : ∀ i, X.x i ≤ cc + 1.32 * l ^ 2
      - 4 * (X.ρ (i + 1) * X.B i 1 0 * X.B i 1 1) / aa := by
    intro i
    have h := X.triS i 1
    have h' := X.A_eq i
    have hz := zl i
    have hz1 := zl (i + 1)
    have hz2 := zl (i + 2)
    have e1 : X.z (i + 1) = X.ρ (i + 1) ^ 2 := rfl
    have e : 4 * (X.ρ (i + 1) * X.B i 1 0 * X.B i 1 1) / aa
        = 2 * (2 * (X.ρ (i + 1) * X.B i 1 0 * X.B i 1 1) / aa) := by ring
    have ex : X.x i = X.A i - 2 * (X.B i 1 0 ^ 2 + X.B i 1 1 ^ 2) := by unfold x A; ring
    rw [e, ex]; unfold cc
    linarith [hz.1, hz1.2, hz2.2]
  have qref : ∀ i, q i < 0.335 := by
    intro i
    have h := xbound i
    have : 0 ≤ 4 * (X.ρ (i + 1) * X.B i 1 0 * X.B i 1 1) / aa := by
      have := X.ρpos (i + 1)
      have := X.Bpos i 1 0
      have := X.Bpos i 1 1
      positivity
    rw [show q i = X.x i / T from rfl, div_lt_iff₀ Tpos]
    linarith
  have q7 : ∀ i, q i ≤ cc - 3 * l / 4 := by
    intro i
    have h := xbound i
    have j1 := (H5 i)
    -- lower bound for the product in the second row
    have row : 4 * X.B i 1 0 * X.B i 1 1
        = T * r (i + 1) - X.A i * q i * r (i + 1) - X.D i * r i * q (i + 1) := by
      have h2 := X.m_col i
      have e1 : T ^ 2 = X.A i ^ 2 - X.D i ^ 2 := (TT i).symm.trans (X.T2_row i)
      have hxj : X.x (i + 1)
          = -(X.B i 0 0 ^ 2 + X.B i 1 0 ^ 2 - X.B i 0 1 ^ 2 - X.B i 1 1 ^ 2) := by
        linear_combination (X.col_diff i)
      have k : 4 * X.B i 1 0 * X.B i 1 1 * T ^ 2
          = 2 * X.m (i + 1) * T ^ 2 - X.A i * X.x i * (2 * X.m (i + 1))
            - X.D i * (2 * X.m i) * X.x (i + 1) := by
        rw [e1, hxj, h2]; unfold A D x m; ring
      rw [qT i, qT (i + 1), mT i, mT (i + 1)] at k
      exact mul_right_cancel₀ (pow_ne_zero 2 Tpos.ne') (by linear_combination k)
    have eρ : X.ρ (i + 1) * r (i + 1) = l := lam (i + 1)
    have p4 : 4 * (X.ρ (i + 1) * X.B i 1 0 * X.B i 1 1)
        = l * (T - X.A i * q i - X.D i * r i * b (i + 1)) := by
      have e : X.ρ (i + 1) * q (i + 1) = l * b (i + 1) := by
        rw [br (i + 1)]
        linear_combination b (i + 1) * eρ
      linear_combination X.ρ (i + 1) * row + (T - X.A i * q i) * eρ - X.D i * r i * e
    have low : 0.603 ≤ T - X.A i * q i - X.D i * r i * b (i + 1) := by
      have hA1 : X.A i ≤ 1 := by rw [tA i]; linarith [(tpos i).1]
      have h1 : X.A i * q i ≤ 0.335 := by
        calc X.A i * q i ≤ 1 * 0.335 := mul_le_mul hA1 (qref i).le (q0 i) (by norm_num)
          _ = 0.335 := by norm_num
      have h2 : X.D i ≤ 0.84 * 0.114 :=
        le_trans (le_abs_self _) (le_trans (Dsmall i) (by linarith only [ls]))
      have h3 : r i * b (i + 1) ≤ 1 * 0.4 :=
        mul_le_mul (r1 i) (bfirst _).le (b0 _) (by norm_num)
      have h4 : X.D i * (r i * b (i + 1)) ≤ 0.84 * 0.114 * (1 * 0.4) :=
        mul_le_mul h2 h3 (mul_nonneg (rpos i).le (b0 _)) (by norm_num)
      linarith only [h1, h4, T977]
    have p4' : 0.603 * l ≤ 4 * (X.ρ (i + 1) * X.B i 1 0 * X.B i 1 1) := by
      rw [p4, mul_comm]; exact mul_le_mul_of_nonneg_left low lpos.le
    have p5 : 1.02 * l ≤ 4 * (X.ρ (i + 1) * X.B i 1 0 * X.B i 1 1) / aa := by
      rw [le_div_iff₀ ha0]
      have : 1.02 * l * aa ≤ 1.02 * l * 0.58779 :=
        mul_le_mul_of_nonneg_left ha'.le (by linarith)
      linarith
    have key : q i * T ≤ (cc - 3 * l / 4) * T := by
      rw [← qT i]
      have h1 : (cc - 3 * l / 4) * (1 - 1.7 * l ^ 2) ≤ (cc - 3 * l / 4) * T :=
        mul_le_mul_of_nonneg_left Tref (by linarith)
      have h2 : (1.32 + 1.7 * cc) * l ≤ 0.27 := by nlinarith only [hc', ls, lpos, hc]
      have h3 := mul_le_mul_of_nonneg_left h2 lpos.le
      have h4 : 0 ≤ l ^ 3 := by positivity
      nlinarith only [h, h1, h3, h4, p5]
    exact le_of_mul_le_mul_right key Tpos
  -- the transversal
  have qc : ∀ i, q i ≤ cc := fun i => by linarith [q7 i]
  have rlow : ∀ i, rs ≤ r i := by
    intro i
    have h1 : q i ^ 2 ≤ cc ^ 2 := pow_le_pow_left₀ (q0 i) (qc i) 2
    have h2 : rs ^ 2 ≤ r i ^ 2 := by rw [rs_sq]; linarith [qr i]
    exact (pow_le_pow_iff_left₀ (by linarith) (rpos i).le two_ne_zero).1 h2
  have bref : ∀ i, b i ≤ 1.052 * q i ∧ b i ≤ 0.3252 := by
    intro i
    have h1 : b i ≤ 1.052 * q i := by
      rw [show b i = q i / r i from rfl, div_le_iff₀ (rpos i)]
      have : 1 ≤ 1.052 * r i := by linarith [rlow i]
      have := mul_le_mul_of_nonneg_left this (q0 i)
      linarith
    exact ⟨h1, by linarith [qc i]⟩
  set t : Fin 3 → ℝ := fun i => X.z i + X.z (i + 1) - X.z (i + 2) with htdef
  have tsmall : ∀ i, t i ≤ 1.22 * l ^ 2 := by
    intro i
    have hb : ∀ j, b j ^ 2 ≤ 0.106 := fun j => by nlinarith only [(bref j).2, b0 j]
    have h : t i = l ^ 2 * (1 + b i ^ 2 + b (i + 1) ^ 2 - b (i + 2) ^ 2) := by
      simp only [htdef]; rw [zb i, zb (i + 1), zb (i + 2)]; ring
    rw [h, mul_comm 1.22]
    exact mul_le_mul_of_nonneg_left (by linarith only [hb i, hb (i + 1), sq_nonneg (b (i + 2))])
      (sq_nonneg l)
  have D2 : ∀ i, |X.D i| ≤ 2.104 * l * q (i + 2) + 0.214 * l ^ 2 := by
    intro i
    refine le_trans (Dabs i) ?_
    have h1 : l * b (i + 2) ≤ l * (1.052 * q (i + 2)) :=
      mul_le_mul_of_nonneg_left (bref _).1 lpos.le
    have h2 : b i * b (i + 1) ≤ 0.3252 * 0.3252 :=
      mul_le_mul (bref _).2 (bref _).2 (b0 _) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg l)
    linarith only [h1, h3, sq_nonneg l]
  have rr : ∀ i j, rs ^ 2 ≤ r i * r j ∧ r i * r j ≤ 1 - q i * q j := by
    intro i j
    constructor
    · rw [sq]; exact mul_le_mul (rlow i) (rlow j) (by linarith) (rpos i).le
    · nlinarith only [qr i, qr j, sq_nonneg (q i - q j), sq_nonneg (r i - r j)]
  have rr904 : ∀ i j, 0.904 ≤ r i * r j := fun i j =>
    le_trans (by nlinarith only [hr]) (rr i j).1
  set g : Fin 3 → ℝ :=
    fun i => -t i + X.D i * (1 - q i * q (i + 1)) / (r i * r (i + 1)) with hgdef
  have gsmall : ∀ i, |g i| ≤ 0.91 * l := by
    intro i
    have hrr : 0 < r i * r (i + 1) := mul_pos (rpos _) (rpos _)
    have hD : |X.D i| ≤ 0.675 * l := by
      refine le_trans (D2 i) ?_
      have h1 : l * q (i + 2) ≤ l * 0.309018 :=
        mul_le_mul_of_nonneg_left (le_trans (qc _) hc'.le) lpos.le
      have h2 : l * l ≤ l * 0.114 := mul_le_mul_of_nonneg_left ls.le lpos.le
      nlinarith only [h1, h2, lpos]
    have hq1 : 0 ≤ 1 - q i * q (i + 1) := le_trans hrr.le (rr _ _).2
    have hq2 : 1 - q i * q (i + 1) ≤ 1 := by
      have := mul_nonneg (q0 i) (q0 (i + 1)); linarith
    have h1 : |X.D i * (1 - q i * q (i + 1)) / (r i * r (i + 1))| ≤ 0.747 * l := by
      rw [abs_div, abs_mul, abs_of_pos hrr, abs_of_nonneg hq1, div_le_iff₀ hrr]
      have h2 : |X.D i| * (1 - q i * q (i + 1)) ≤ 0.675 * l * 1 :=
        mul_le_mul hD hq2 hq1 (by linarith)
      have h3 := mul_le_mul_of_nonneg_left (rr904 i (i + 1)) (by linarith : (0:ℝ) ≤ 0.747 * l)
      linarith
    have h4 : |t i| ≤ 0.14 * l := by
      rw [abs_of_pos (tpos i).1]
      have h2 : l * l ≤ l * 0.114 := mul_le_mul_of_nonneg_left ls.le lpos.le
      nlinarith only [tsmall i, h2, lpos]
    have := abs_add_le (-t i) (X.D i * (1 - q i * q (i + 1)) / (r i * r (i + 1)))
    rw [abs_neg] at this
    calc |g i| ≤ |t i| + |X.D i * (1 - q i * q (i + 1)) / (r i * r (i + 1))| := this
      _ ≤ 0.91 * l := by linarith
  have g11 : ∀ i, |g i| ≤ 0.104 := fun i => le_trans (gsmall i) (by linarith)
  have g1pos : ∀ i, 0 < 1 + g i := fun i => by
    have := (abs_le.1 (g11 i)).1; linarith
  have logb : ∀ i, g i - 0.64 * g i ^ 2 ≤ Real.log (1 + g i) := by
    intro i
    have h := g11 i
    have h1 : |(-g i)| < 1 := by rw [abs_neg]; linarith
    have := Real.abs_log_sub_add_sum_range_le h1 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at this
    have h2 := (abs_le.1 this).1
    have h3 : |g i| ^ (2 + 1) / (1 - |g i|) ≤ 0.14 * g i ^ 2 := by
      rw [div_le_iff₀ (by linarith), pow_succ, sq_abs]
      have : |g i| ≤ 0.14 * (1 - |g i|) := by linarith
      have := mul_le_mul_of_nonneg_left this (sq_nonneg (g i))
      linarith
    norm_num at h2 h3 ⊢
    linarith only [h2, h3]
  set R := r 0 * r 1 * r 2 with hRdef
  have Rpos : 0 < R := mul_pos (mul_pos (rpos 0) (rpos 1)) (rpos 2)
  have R1 : R ≤ 1 := by
    have h1 : r 0 * r 1 ≤ 1 := by
      calc r 0 * r 1 ≤ 1 * 1 := mul_le_mul (r1 0) (r1 1) (rpos 1).le (by norm_num)
        _ = 1 := by norm_num
    calc R ≤ 1 * 1 := mul_le_mul h1 (r1 2) (rpos 2).le (by norm_num)
      _ = 1 := by norm_num
  set p := X.B 0 0 0 * X.B 1 0 0 * X.B 2 0 0 with hpdef
  have ppos : 0 < p := mul_pos (mul_pos (X.Bpos _ _ _) (X.Bpos _ _ _)) (X.Bpos _ _ _)
  have p8 : R * (1 + (g 0 + g 1 + g 2) / 2 - 0.32 * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2)) ≤ 8 * p := by
    have htv := X.tv 0 0 0
    simp only [zero_add] at htv
    have four : ∀ i, 4 * (X.B i 0 0 * X.B i 1 1) = r i * r (i + 1) * (1 + g i) := by
      intro i
      have hP := (H5 i).2
      have hD : 2 * (X.B i 0 0 * X.B i 1 1 - X.B i 0 1 * X.B i 1 0) = X.D i := rfl
      have hrr : r i * r (i + 1) ≠ 0 := (mul_pos (rpos _) (rpos _)).ne'
      have e : r i * r (i + 1) * g i
          = -(r i * r (i + 1)) * t i + X.D i * (1 - q i * q (i + 1)) := by
        have c : r i * r (i + 1) * (X.D i * (1 - q i * q (i + 1)) / (r i * r (i + 1)))
            = X.D i * (1 - q i * q (i + 1)) := mul_div_cancel₀ _ hrr
        simp only [hgdef]
        linear_combination c
      have hA : X.A i = 1 - t i := tA i
      rw [hA] at hP
      linear_combination hP + hD - e
    have f0 := four 0
    have f1 := four 1
    have f2 := four 2
    simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl] at f0 f1 f2
    have sq8 : (8 * p) ^ 2 = R ^ 2 * ((1 + g 0) * (1 + g 1) * (1 + g 2)) := by
      have e : (8 * p) ^ 2 = (4 * (X.B 0 0 0 * X.B 0 1 1)) * (4 * (X.B 1 0 0 * X.B 1 1 1))
          * (4 * (X.B 2 0 0 * X.B 2 1 1)) := by
        rw [sq]
        conv_lhs => arg 2; rw [hpdef, htv]
        rw [hpdef]; ring
      rw [e, f0, f1, f2, hRdef]; ring
    set E := (g 0 + g 1 + g 2) / 2 - 0.32 * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) with hE
    have hexp : (Real.exp E) ^ 2 ≤ (1 + g 0) * (1 + g 1) * (1 + g 2) := by
      have hpos : 0 < (1 + g 0) * (1 + g 1) * (1 + g 2) :=
        mul_pos (mul_pos (g1pos 0) (g1pos 1)) (g1pos 2)
      rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le hpos,
        Real.log_mul (mul_pos (g1pos 0) (g1pos 1)).ne' (g1pos 2).ne',
        Real.log_mul (g1pos 0).ne' (g1pos 1).ne', hE]
      push_cast
      linarith [logb 0, logb 1, logb 2]
    have h1 : (R * Real.exp E) ^ 2 ≤ (8 * p) ^ 2 := by
      rw [sq8, mul_pow]; exact mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
    have h2 := (pow_le_pow_iff_left₀ (mul_nonneg Rpos.le (Real.exp_pos _).le)
      (by positivity) two_ne_zero).1 h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ Rpos.le) h2
    have := Real.add_one_le_exp E
    rw [hE] at this ⊢
    linarith
  -- the transversal inequality
  have htr := X.tvT 0 0 0
  rw [← hpdef] at htr
  have W4 : 4 * (X.B 0 0 0 ^ 2 + X.B 1 0 0 ^ 2 + X.B 2 0 0 ^ 2)
      = (1 - t 0) + (1 - t 1) + (1 - t 2)
        + ((-(1 - t 0) * q 0 * q 1 + X.D 0 * r 0 * r 1)
          + (-(1 - t 1) * q 1 * q 2 + X.D 1 * r 1 * r 2)
          + (-(1 - t 2) * q 2 * q 0 + X.D 2 * r 2 * r 0)) := by
    have key : ∀ i, 4 * X.B i 0 0 ^ 2 = X.A i
        + (-X.A i * q i * q (i + 1) + X.D i * r i * r (i + 1)) + X.x i - X.x (i + 1) := by
      intro i
      have h1 := X.col_diff i
      have h2 := (H5 i).1
      rw [← h2]
      have ex : X.x i = X.B i 0 0 ^ 2 + X.B i 0 1 ^ 2 - X.B i 1 0 ^ 2 - X.B i 1 1 ^ 2 := rfl
      have eA : X.A i = X.B i 0 0 ^ 2 + X.B i 0 1 ^ 2 + X.B i 1 0 ^ 2 + X.B i 1 1 ^ 2 := rfl
      linear_combination h1 - ex - eA
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    have a0 : X.A 0 = 1 - t 0 := tA 0
    have a1 : X.A 1 = 1 - t 1 := tA 1
    have a2 : X.A 2 = 1 - t 2 := tA 2
    simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, a0, a1, a2] at k0 k1 k2
    linear_combination k0 + k1 + k2
  have main : 8 * p + aa * ((t 0 + t 1 + t 2)
      - ((-(1 - t 0) * q 0 * q 1 + X.D 0 * r 0 * r 1)
          + (-(1 - t 1) * q 1 * q 2 + X.D 1 * r 1 * r 2)
          + (-(1 - t 2) * q 2 * q 0 + X.D 2 * r 2 * r 0))) ≤ rs := by
    have h := mul_le_mul_of_nonneg_left htr (by positivity : (0:ℝ) ≤ 4 * aa)
    have e : 4 * aa * (aa ^ 2 + 2 * p / aa) = 4 * aa ^ 3 + 8 * p := by
      field_simp; ring
    rw [e, show 4 * aa * (X.B 0 0 0 ^ 2 + X.B 1 0 0 ^ 2 + X.B 2 0 0 ^ 2)
        = aa * (4 * (X.B 0 0 0 ^ 2 + X.B 1 0 0 ^ 2 + X.B 2 0 0 ^ 2)) by ring, W4] at h
    unfold rs
    linear_combination h
  -- linearise in t and D
  have term : ∀ i j k : Fin 3, k = i + 2 → j = i + 1 →
      -(0.113 * (2.104 * l * q k + 0.214 * l ^ 2))
        ≤ t i * (aa * (1 - q i * q j) - R / 2)
          + X.D i * (r k * (1 - q i * q j) / 2 - aa * (r i * r j)) := by
    intro i j k hk hj
    have htn : 0 ≤ t i := by
      have := (tpos i).1
      exact this.le
    have hqq : q i * q j ≤ 0.0956 := by
      have := mul_le_mul (le_trans (qc i) hc'.le) (le_trans (qc j) hc'.le) (q0 _) (by norm_num)
      exact this.trans (by norm_num)
    have c1 : 0 ≤ aa * (1 - q i * q j) - R / 2 := by
      have := mul_le_mul ha.le (by linarith only [hqq] : (0.9044:ℝ) ≤ 1 - q i * q j)
        (by norm_num) ha0.le
      norm_num at this
      linarith only [this, R1]
    set C := aa * (r i * r j) - r k * (1 - q i * q j) / 2 with hC
    have hq1 : 0 ≤ 1 - q i * q j := le_trans (mul_pos (rpos _) (rpos _)).le (rr _ _).2
    have C0 : 0 ≤ C := by
      have h1 : r k * (1 - q i * q j) ≤ 1 := by
        have h4 : 1 - q i * q j ≤ 1 := sub_le_self _ (mul_nonneg (q0 i) (q0 j))
        exact (mul_le_mul (r1 k) h4 hq1 zero_le_one).trans_eq (one_mul 1)
      have h3 := mul_le_mul ha.le (rr904 i j) (by norm_num) ha0.le
      norm_num at h3
      linarith only [h1, h3, hC]
    have C1 : C ≤ 0.113 := by
      have h1 : r i * r j * rs ≤ r k * (1 - q i * q j) := by
        rw [mul_comm (r k)]
        exact mul_le_mul (rr i j).2 (rlow k) (by linarith) hq1
      have h2 : r i * r j ≤ 1 := (rr i j).2.trans (sub_le_self _ (mul_nonneg (q0 i) (q0 j)))
      have h3 : (r i * r j) * (aa - rs / 2) ≤ 1 * 0.113 :=
        mul_le_mul h2 (by linarith only [ha', hr]) (by linarith only [ha, hr']) zero_le_one
      rw [hC]; linear_combination h3 + h1 / 2
    have hD := D2 i
    rw [← hk] at hD
    have h1 : X.D i * C ≤ (2.104 * l * q k + 0.214 * l ^ 2) * 0.113 :=
      mul_le_mul (le_trans (le_abs_self _) hD) C1 C0 (le_trans (abs_nonneg _) hD)
    have h2 := mul_nonneg htn c1
    have e : X.D i * (r k * (1 - q i * q j) / 2 - aa * (r i * r j)) = -(X.D i * C) := by
      rw [hC]; ring
    rw [e]; linarith only [h1, h2]
  have T0' := term 0 1 2 rfl rfl
  have T1' := term 1 2 0 rfl rfl
  have T2' := term 2 0 1 rfl rfl
  have gsq : R * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) ≤ 3 * (0.91 * l) ^ 2 := by
    have h : ∀ i, g i ^ 2 ≤ (0.91 * l) ^ 2 := fun i => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (gsmall i) 2
    have h1 : R * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) ≤ 1 * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) :=
      mul_le_mul_of_nonneg_right R1 (by positivity)
    linarith [h 0, h 1, h 2]
  have Rg : ∀ i j k : Fin 3, j = i + 1 → R = r i * r j * r k →
      R * g i = -(R * t i) + X.D i * r k * (1 - q i * q j) := by
    intro i j k hj hR
    have hrr : r i * r j ≠ 0 := (mul_pos (rpos _) (rpos _)).ne'
    have e : r i * r j * (X.D i * (1 - q i * q j) / (r i * r j)) = X.D i * (1 - q i * q j) :=
      mul_div_cancel₀ _ hrr
    simp only [hgdef, ← hj]
    rw [hR]
    linear_combination r k * e
  have g0 := Rg 0 1 2 rfl hRdef
  have g1 := Rg 1 2 0 rfl (by rw [hRdef]; ring)
  have g2 := Rg 2 0 1 rfl (by rw [hRdef]; ring)
  have sb := scalar_bound lpos ls (q0 0) (q7 0) (q0 1) (q7 1) (q0 2) (q7 2)
  have sr : ∀ i, √(1 - q i ^ 2) = r i := fun i => by
    rw [show 1 - q i ^ 2 = r i ^ 2 by linarith [qr i], Real.sqrt_sq (rpos i).le]
  rw [sr 0, sr 1, sr 2, ← hRdef] at sb
  have small : 0 < l ^ 2 := by positivity
  have p8' : R + (R * g 0 + R * g 1 + R * g 2) / 2
      - 0.32 * (R * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2)) ≤ 8 * p := by
    linear_combination p8
  rw [g0, g1, g2] at p8'
  have q02 : 0 ≤ l * (q 0 + q 1 + q 2) :=
    mul_nonneg lpos.le (by linarith [q0 0, q0 1, q0 2])
  linarith

/-- No block system with a small smallest inner entry exists. -/
theorem false_of_small (hsmall : X.ρ 0 < 0.114) (hmin : ∀ i s t, X.ρ 0 ≤ X.B i s t) :
    False := by
  have main : ∀ Y : Blocks, Y.ρ 0 < 0.114 → (∀ i s t, Y.ρ 0 ≤ Y.B i s t) →
      Y.ρ 1 ≤ Y.ρ 2 → False := by
    intro Y hs hm h2
    have flipx : ∀ f : Fin 3 → Fin 2, ∀ i, (Y.flip f).x i
        = if f i = 0 then Y.x i else -Y.x i := by
      intro f i
      unfold x flip
      dsimp only
      generalize f (i + 1) = u, f i = v
      fin_cases u <;> fin_cases v <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, add_zero, zero_add,
          show (1 : Fin 2) + 1 = 0 from rfl, one_ne_zero, ite_true, ite_false] <;> ring
    refine (Y.flip fun i => if 0 ≤ Y.x i then 0 else 1).false_of_oriented ?_ hs
      (fun i s t => hm _ _ _) h2
    intro i
    rw [flipx]
    by_cases h : 0 ≤ Y.x i
    · simp [h]
    · simp only [h, ite_false, one_ne_zero]
      linarith
  rcases le_total (X.ρ 1) (X.ρ 2) with h | h
  · exact main X hsmall hmin h
  · exact main X.rev hsmall (fun i s t => hmin _ _ _) h

end Blocks

end GTZSixRows
