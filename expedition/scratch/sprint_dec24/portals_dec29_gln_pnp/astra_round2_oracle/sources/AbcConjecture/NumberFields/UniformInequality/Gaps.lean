module
public import AbcConjecture.NumberFields.Foundations.UniformReduction

@[expose] public section

noncomputable section
namespace AbcNumberFields.UniformInequality

theorem gap0 {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s) (hw : 1 ≤ w) (hy : 0 ≤ y)
    (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y) (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) + 22 * w * y ≤
      T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hsw : s ≤ s * w := le_mul_of_one_le_right hs hw
  have L0 : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) L0)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 3 * s + 1 by positivity)
  have h4 : y ≤ w * y := le_mul_of_one_le_left hy hw
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have h6 : 0 ≤ s * y := mul_nonneg hs hy
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) + 22 * w * y ≤
      (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by nlinarith
  have hdT : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  have h7 : 22 * w * y ≤ d * T * (22 * w * y) := le_mul_of_one_le_left (by positivity) hdT
  have h8 := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)
  nlinarith

theorem gap1 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G)
    (hS0 : 0 ≤ S) (ho : 0 ≤ o) (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o)
    (hN : d * (h - o) ≤ N) : d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have hdo : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have hdκ : 0 ≤ d * κ := by positivity
  have hG8 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G)
  have h2 := mul_le_mul_of_nonneg_left hS h0
  have h3 : d * h - h / 8 ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ G)
  have h5 : μ ≤ 9 / 8 * h := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 hdκ
  have h7 : 8 * (d * κ) ≤ G := by nlinarith
  have h8 := mul_le_mul_of_nonneg_left h7 h0
  have h9 := mul_le_mul_of_nonneg_left hG8 h0
  have h10 := mul_nonneg h0 hS0
  nlinarith

theorem mul_sum_gap_le_gap_succ {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 7 * d * ∑ i ∈ Finset.range j, GG d κ (i + 1) ≤ GG d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : GG d κ (j + 1 + 1) = 8 * d * GG d κ (j + 1) := by unfold GG; ring
    have := Nat.le_mul_of_pos_left (GG d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem gap_mono₂ {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : GG d κ i ≤ GG d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem mul_le_gap_succ {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 8 * d * (κ + 1) ≤ GG d κ (j + 1) := by
  have := gap_mono₂ hd κ (show 1 ≤ j + 1 by omega)
  rwa [GG, pow_one] at this

theorem kA_lower_bounds {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ kA d r s l m κ ∧ 50 * d ≤ kA d r s l m κ ∧ ∀ j < d + 1, gg d s l m κ j ≤ kA d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < TT m * (l + s + 1) + GG d κ (d + 1) := by unfold TT; positivity
  have h2 : 100 * d * r ^ 4 ≤ kA d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : TT m * (l + s + 1) + GG d κ (d + 1) ≤ kA d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (gap_mono₂ hd κ hj.le)

theorem gam_div (d r s l m κ : ℕ) (ω : FieldLetter r → ℝ) {J : ℝ} (hJ : 0 < J) (j : ℕ) :
    gam d r s l m κ (fun x => ω x / J) j = gam d r s l m κ ω j / J := by
  cases j with
  | zero => simp only [gam]; ring
  | succ j => simp only [gam, max_div_div_right hJ.le]; ring

theorem gam_nonneg {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {ω : FieldLetter r → ℝ} (h : ∀ x, 0 ≤ ω x) (j : ℕ) :
    0 ≤ gam d r s l m κ ω j := by
  have h1 := h FieldLetter.a0
  have h2 := h FieldLetter.b0
  have h3 := h FieldLetter.al
  have h4 := h FieldLetter.be
  have h5 := h FieldLetter.c
  have h6 := h FieldLetter.m
  have h7 : 0 ≤ max (ω FieldLetter.a) (max (ω FieldLetter.b) (ω FieldLetter.c)) := (h FieldLetter.a).trans (le_max_left _ _)
  have h8 : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j with
  | zero => simp only [gam]; positivity
  | succ j => simp only [gam]; positivity

theorem rN_ge (d t : ℕ) : 8 * d ≤ rN d t := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have e : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  unfold rN
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem two_mul_add_one_le_lN (s d t : ℕ) : 2 * s + 1 ≤ lN s d t := by
  have h : 0 < (t + 2) * 2 ^ (d + 2) := by positivity
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) h
  unfold lN
  rw [mul_assoc]
  omega

end AbcNumberFields.UniformInequality
