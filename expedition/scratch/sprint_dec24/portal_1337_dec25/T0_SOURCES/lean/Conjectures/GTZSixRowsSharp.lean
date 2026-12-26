import Conjectures.GTZSixRows

/-!
# The sharp bound: zero entries, the theorem and the attaining matrix

The main statements are `exists_good_rows`, `exists_better_rows` and `attained`.
-/

set_option linter.unusedSimpArgs false

namespace GTZSixRows

open Matrix

variable {M : Matrix (Fin 6) (Fin 6) ℝ}

/-! ## The case with a zero entry -/

lemma zero_bound {q₁ q₂ q₃ : ℝ} (h₁ : 0 ≤ q₁) (h₁' : q₁ ≤ cc) (h₂ : 0 ≤ q₂) (h₂' : q₂ ≤ cc)
    (h₃ : 0 ≤ q₃) (h₃' : q₃ ≤ cc) :
    rs ≤ √(1 - q₁ ^ 2) * √(1 - q₂ ^ 2) * √(1 - q₃ ^ 2)
      + aa * (q₁ * q₂ + q₁ * q₃ + q₂ * q₃) := by
  obtain ⟨ha, ha'⟩ := aa_bounds
  obtain ⟨hc, hc'⟩ := cc_bounds
  obtain ⟨hr, hr'⟩ := rs_bounds
  have hb : 0 < cc := by linarith
  have hs : √(1 - cc ^ 2) = rs := by
    rw [← rs_sq, Real.sqrt_sq (by linarith)]
  have hc1 := sqrt_chord hb (by linarith) h₁ h₁'
  have hc2 := sqrt_chord hb (by linarith) h₂ h₂'
  have hc3 := sqrt_chord hb (by linarith) h₃ h₃'
  rw [hs] at hc1 hc2 hc3
  have t0 : ∀ q : ℝ, 0 ≤ q → 0 ≤ q / cc := fun q hq => div_nonneg hq hb.le
  have t1 : ∀ q : ℝ, q ≤ cc → q / cc ≤ 1 := fun q hq => (div_le_one hb).2 hq
  have pos : ∀ q : ℝ, 0 ≤ q → q ≤ cc → 0 ≤ 1 - q / cc * (1 - rs) := fun q hq hq' => by
    have := mul_le_mul (t1 q hq') (by linarith : 1 - rs ≤ 1) (by linarith) zero_le_one
    linarith
  have hprod : (1 - q₁ / cc * (1 - rs)) * (1 - q₂ / cc * (1 - rs)) * (1 - q₃ / cc * (1 - rs))
      ≤ √(1 - q₁ ^ 2) * √(1 - q₂ ^ 2) * √(1 - q₃ ^ 2) :=
    mul_le_mul (mul_le_mul hc1 hc2 (pos _ h₂ h₂') (Real.sqrt_nonneg _)) hc3 (pos _ h₃ h₃')
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsq := rs_sq
  have f2 : rs ≤ rs ^ 2 + aa * cc ^ 2 - 2 * 0 := by
    have : 0.587 * cc ^ 2 ≤ aa * cc ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have : cc ^ 2 ≤ 0.0956 := by nlinarith
    rw [hsq]; nlinarith
  have f3 : rs ≤ rs ^ 3 + 3 * (aa * cc ^ 2) - 3 * 0 := by
    have h1 : 0.587 * 0.0954 ≤ aa * cc ^ 2 :=
      mul_le_mul (by linarith) (by nlinarith) (by norm_num) (by linarith)
    have h2 : 0.951 ^ 3 ≤ rs ^ 3 := pow_le_pow_left₀ (by norm_num) hr.le 3
    norm_num at h1 h2 ⊢
    linarith
  have hm := multilinear_min (s := rs) (A := aa * cc ^ 2) (L := 0) (R := rs)
    (t0 _ h₁) (t1 _ h₁') (t0 _ h₂) (t1 _ h₂') (t0 _ h₃) (t1 _ h₃')
    (by linarith) (by linarith) f2 f3
  have e1 : aa * cc ^ 2 * (q₁ / cc * (q₂ / cc) + q₁ / cc * (q₃ / cc) + q₂ / cc * (q₃ / cc))
      = aa * (q₁ * q₂ + q₁ * q₃ + q₂ * q₃) := by
    field_simp
  rw [e1] at hm
  linarith

lemma matching (a b c d e f : Bool) :
    (a || b || d) = true → (a || c || e) = true → (b || c || f) = true →
    (d || e || f) = true →
    (a && b && d) = false → (a && c && e) = false → (b && c && f) = false →
    (d && e && f) = false →
    (a && f) = true ∨ (b && e) = true ∨ (c && d) = true := by
  revert a b c d e f
  decide

/-- Some principal block of order three is at or below the threshold. -/
def Good (M : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ W M i j k ≤ aa ^ 2 + 2 * |P M i j k| / aa

lemma Good.of_relabel {σ : Fin 6 → Fin 6} (hσ : Function.Injective σ)
    (h : Good (relabel M σ fun _ => 1)) : Good M := by
  obtain ⟨i, j, k, h1, h2, h3, h⟩ := h
  refine ⟨σ i, σ j, σ k, hσ.ne h1, hσ.ne h2, hσ.ne h3, ?_⟩
  simpa [W, P, relabel] using h

/-- Three zero pairs, oriented so that the first vertex of each pair carries at least half of
the mass toward the next pair. -/
lemma good_of_three_zeros (h : Inv6 M) (z01 : M 0 1 = 0) (z23 : M 2 3 = 0) (z45 : M 4 5 = 0)
    (o1 : M 1 2 ^ 2 + M 1 3 ^ 2 ≤ M 0 2 ^ 2 + M 0 3 ^ 2)
    (o2 : M 3 4 ^ 2 + M 3 5 ^ 2 ≤ M 2 4 ^ 2 + M 2 5 ^ 2)
    (o3 : M 0 5 ^ 2 + M 1 5 ^ 2 ≤ M 0 4 ^ 2 + M 1 4 ^ 2) : Good M := by
  by_contra hg
  have hs : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → aa ^ 2 + 2 * |P M i j k| / aa < W M i j k :=
    fun i j k h1 h2 h3 => lt_of_not_ge fun c => hg ⟨i, j, k, h1, h2, h3, c⟩
  have ha0 := aa_pos
  have low : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → aa ^ 2 < W M i j k := fun i j k h1 h2 h3 =>
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (hs i j k h1 h2 h3)
  have z10 : M 1 0 = 0 := by rw [h.symm]; exact z01
  have z32 : M 3 2 = 0 := by rw [h.symm]; exact z23
  have z54 : M 5 4 = 0 := by rw [h.symm]; exact z45
  have s : ∀ i j : Fin 6, j < i → M i j = M j i := fun i j _ => h.symm i j
  have e : ∀ i j, i ≠ j → M i 0 * M 0 j + M i 1 * M 1 j + M i 2 * M 2 j + M i 3 * M 3 j
      + M i 4 * M 4 j + M i 5 * M 5 j = 0 := fun i j hij => by rw [h.sum, ite_eq_right hij]
  have d : ∀ i, M i 0 * M 0 i + M i 1 * M 1 i + M i 2 * M 2 i + M i 3 * M 3 i
      + M i 4 * M 4 i + M i 5 * M 5 i = 1 := fun i => by rw [h.sum, ite_eq_left rfl]
  have d0 := d 0
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  have d4 := d 4
  have d5 := d 5
  have e02 := e 0 2 (by decide)
  have e03 := e 0 3 (by decide)
  have e12 := e 1 2 (by decide)
  have e13 := e 1 3 (by decide)
  have e04 := e 0 4 (by decide)
  have e05 := e 0 5 (by decide)
  have e14 := e 1 4 (by decide)
  have e15 := e 1 5 (by decide)
  have e24 := e 2 4 (by decide)
  have e25 := e 2 5 (by decide)
  have e34 := e 3 4 (by decide)
  have e35 := e 3 5 (by decide)
  have W024 := hs 0 2 4 (by decide) (by decide) (by decide)
  have W123 := low 1 2 3 (by decide) (by decide) (by decide)
  have W345 := low 3 4 5 (by decide) (by decide) (by decide)
  have W501 := low 5 0 1 (by decide) (by decide) (by decide)
  unfold W at W024 W123 W345 W501
  unfold P at W024
  simp only [h.diag, z01, z10, z23, z32, z45, z54, s 2 0 (by decide), s 3 0 (by decide),
    s 4 0 (by decide), s 5 0 (by decide), s 2 1 (by decide), s 3 1 (by decide),
    s 4 1 (by decide), s 5 1 (by decide), s 4 2 (by decide), s 5 2 (by decide),
    s 4 3 (by decide), s 5 3 (by decide), mul_zero, zero_mul, add_zero, zero_add]
    at d0 d1 d2 d3 d4 d5 e02 e03 e12 e13 e04 e05 e14 e15 e24 e25 e34 e35 W123 W345 W501
  generalize M 0 2 = p, M 0 3 = q, M 1 2 = r, M 1 3 = t, M 0 4 = u, M 0 5 = v, M 1 4 = w,
    M 1 5 = x, M 2 4 = k, M 2 5 = l, M 3 4 = m, M 3 5 = n at *
  have nP : p ^ 2 + q ^ 2 + r ^ 2 + t ^ 2 = 1 := by
    linear_combination (d0 + d1 + d2 + d3 - d4 - d5) / 2
  have nQ : u ^ 2 + v ^ 2 + w ^ 2 + x ^ 2 = 1 := by
    linear_combination (d0 + d1 - d2 - d3 + d4 + d5) / 2
  have nR : k ^ 2 + l ^ 2 + m ^ 2 + n ^ 2 = 1 := by
    linear_combination (-d0 - d1 + d2 + d3 + d4 + d5) / 2
  have z4 : ∀ a b c d D : ℝ, D ≠ 0 → a * D = 0 → b * D = 0 → c * D = 0 → d * D = 0 →
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 → False := by
    intro a b c d D hD ha hb hc hd h1
    rw [(mul_eq_zero.1 ha).resolve_right hD, (mul_eq_zero.1 hb).resolve_right hD,
      (mul_eq_zero.1 hc).resolve_right hD, (mul_eq_zero.1 hd).resolve_right hD] at h1
    norm_num at h1
  -- each block has rank one
  have detR : k * n - l * m = 0 := by
    by_contra c
    exact z4 u v w x _ c (by linear_combination n * e02 - l * e03)
      (by linear_combination k * e03 - m * e02) (by linear_combination n * e12 - l * e13)
      (by linear_combination k * e13 - m * e12) nQ
  have detQ : u * x - v * w = 0 := by
    by_contra c
    exact z4 p q r t _ c (by linear_combination x * e24 - w * e25)
      (by linear_combination x * e34 - w * e35) (by linear_combination u * e25 - v * e24)
      (by linear_combination u * e35 - v * e34) nP
  have detP : p * t - q * r = 0 := by
    by_contra c
    exact z4 k l m n _ c (by linear_combination t * e04 - q * e14)
      (by linear_combination t * e05 - q * e15) (by linear_combination p * e14 - r * e04)
      (by linear_combination p * e15 - r * e05) nR
  have rank1 : ∀ a b c d : ℝ, a * d - b * c = 0 → a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 →
      a ^ 2 = (a ^ 2 + b ^ 2) * (a ^ 2 + c ^ 2) := by
    intro a b c d h1 h2
    linear_combination (-(a ^ 2)) * h2 + (a * d + b * c) * h1
  have rp := rank1 p q r t detP nP
  have ru := rank1 u v w x detQ nQ
  have rk := rank1 k l m n detR nR
  set α := p ^ 2 + q ^ 2 with hα
  set β := k ^ 2 + l ^ 2 with hβ
  set γ := u ^ 2 + w ^ 2 with hγ
  have c1 : p ^ 2 + r ^ 2 = 1 - β := by linear_combination d2 - hβ
  have c2 : u ^ 2 + v ^ 2 = 1 - α := by linear_combination d0 - hα
  have c3 : k ^ 2 + m ^ 2 = 1 - γ := by linear_combination d4 - hγ
  rw [c1] at rp
  rw [c2] at ru
  rw [c3] at rk
  set q₁ := 2 * α - 1 with hq1
  set q₂ := 2 * β - 1 with hq2
  set q₃ := 2 * γ - 1 with hq3
  have q10 : 0 ≤ q₁ := by linarith only [hq1, hα, o1, nP]
  have q20 : 0 ≤ q₂ := by linarith only [hq2, hβ, o2, nR]
  have q30 : 0 ≤ q₃ := by linarith only [hq3, hγ, o3, nQ]
  have q1c : q₁ ≤ cc := by unfold cc; linarith only [hq1, hα, W123, nP]
  have q2c : q₂ ≤ cc := by unfold cc; linarith only [hq2, hβ, W345, nR]
  have q3c : q₃ ≤ cc := by unfold cc; linarith only [hq3, hγ, W501, nQ]
  have zb := zero_bound q10 q1c q20 q2c q30 q3c
  obtain ⟨_, hc⟩ := cc_bounds
  have pos : ∀ z : ℝ, 0 ≤ z → z ≤ cc → 0 ≤ 1 - z ^ 2 := fun z h0 h1 => by
    nlinarith only [h0, h1, hc]
  have p1 := pos _ q10 q1c
  have p2 := pos _ q20 q2c
  have p3 := pos _ q30 q3c
  have prod : √(1 - q₁ ^ 2) * √(1 - q₂ ^ 2) * √(1 - q₃ ^ 2) = 8 * |p * u * k| := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    have e : (8 * |p * u * k|) ^ 2 = 64 * (p ^ 2 * u ^ 2 * k ^ 2) := by
      rw [mul_pow, sq_abs]; ring
    rw [e, mul_pow, mul_pow, Real.sq_sqrt p1, Real.sq_sqrt p2, Real.sq_sqrt p3, rp, ru, rk, hq1,
      hq2, hq3]
    ring
  rw [prod] at zb
  have W4 : 4 * (p ^ 2 + u ^ 2 + k ^ 2) = 3 - (q₁ * q₂ + q₁ * q₃ + q₂ * q₃) := by
    rw [rp, ru, rk, hq1, hq2, hq3]; ring
  have h1 := mul_lt_mul_of_pos_left W024 (by linarith only [ha0] : (0:ℝ) < 4 * aa)
  have e1 : 4 * aa * (aa ^ 2 + 2 * |p * u * k| / aa) = 4 * aa ^ 3 + 8 * |p * u * k| := by
    field_simp; ring
  rw [e1, show 4 * aa * (p ^ 2 + u ^ 2 + k ^ 2) = aa * (4 * (p ^ 2 + u ^ 2 + k ^ 2)) by ring,
    W4] at h1
  unfold rs at zb
  linarith only [h1, zb]

/-- Exchange the two vertices inside chosen pairs. -/
def swaps (a b c : Bool) : Fin 6 → Fin 6 :=
  ![bif a then 1 else 0, bif a then 0 else 1, bif b then 3 else 2, bif b then 2 else 3,
    bif c then 5 else 4, bif c then 4 else 5]

lemma swaps_injective (a b c : Bool) : Function.Injective (swaps a b c) := by
  revert a b c; decide

lemma good_of_pairs (h : Inv6 M) (z01 : M 0 1 = 0) (z23 : M 2 3 = 0) (z45 : M 4 5 = 0) :
    Good M := by
  have z10 : M 1 0 = 0 := by rw [h.symm]; exact z01
  have z32 : M 3 2 = 0 := by rw [h.symm]; exact z23
  have z54 : M 5 4 = 0 := by rw [h.symm]; exact z45
  obtain ⟨a, ha⟩ : ∃ a : Bool, a = decide (M 0 2 ^ 2 + M 0 3 ^ 2 < M 1 2 ^ 2 + M 1 3 ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, b = decide (M 2 4 ^ 2 + M 2 5 ^ 2 < M 3 4 ^ 2 + M 3 5 ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Bool, c = decide (M 0 4 ^ 2 + M 1 4 ^ 2 < M 0 5 ^ 2 + M 1 5 ^ 2) :=
    ⟨_, rfl⟩
  refine Good.of_relabel (swaps_injective a b c) ?_
  have iN := h.relabel (swaps_injective a b c) (ε := fun _ => 1) (by simp)
  have e : ∀ x y, relabel M (swaps a b c) (fun _ => 1) x y
      = M (swaps a b c x) (swaps a b c y) := fun x y => by simp [relabel]
  have s31 : M 3 1 = M 1 3 := h.symm _ _
  have s21 : M 2 1 = M 1 2 := h.symm _ _
  have s30 : M 3 0 = M 0 3 := h.symm _ _
  have s20 : M 2 0 = M 0 2 := h.symm _ _
  have s42 : M 4 2 = M 2 4 := h.symm _ _
  have s52 : M 5 2 = M 2 5 := h.symm _ _
  have s43 : M 4 3 = M 3 4 := h.symm _ _
  have s53 : M 5 3 = M 3 5 := h.symm _ _
  apply good_of_three_zeros iN
  all_goals
    cases a <;> cases b <;> cases c <;>
      simp only [e]
  all_goals
    simp only [swaps, Matrix.cons_val, Bool.cond_true, Bool.cond_false, z01, z10, z23, z32,
      z45, z54]
  all_goals
    have ha' := ha.symm
    have hb' := hb.symm
    have hc' := hc.symm
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at ha' hb' hc'
    linarith only [ha', hb', hc']

lemma good_of_zero (h : Inv6 M) {i j : Fin 6} (hij : i ≠ j) (h0 : M i j = 0) : Good M := by
  by_contra hg
  set σ : Equiv.Perm (Fin 6) :=
    (Equiv.swap 1 (Equiv.swap 0 i j)).trans (Equiv.swap 0 i) with hσ
  have s0 : σ 0 = i := by
    have : Equiv.swap 0 i j ≠ 0 := by
      intro c
      have := congrArg (Equiv.swap 0 i) c
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact hij this.symm
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) this.symm,
      Equiv.swap_apply_left]
  have s1 : σ 1 = j := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  set N := relabel M σ (fun _ => 1) with hN
  have iN : Inv6 N := h.relabel σ.injective (by simp)
  have gN : ¬ Good N := fun c => hg (Good.of_relabel σ.injective c)
  have n01 : N 0 1 = 0 := by simp [hN, relabel, s0, s1, h0]
  have tri : ∀ k l m : Fin 6, k ≠ l → k ≠ m → l ≠ m →
      (decide (N k l = 0) && decide (N k m = 0) && decide (N l m = 0)) = false := by
    intro k l m h1 h2 h3
    refine Bool.eq_false_iff.2 fun c => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    refine gN ⟨k, l, m, h1, h2, h3, ?_⟩
    simp only [W, P, c.1.1, c.1.2, c.2, mul_zero, abs_zero, zero_div, add_zero,
      zero_pow two_ne_zero]
    exact sq_nonneg _
  have cov : ∀ k l m n : Fin 6, Function.Injective ![0, 1, k, l, m, n] →
      (decide (N l m = 0) || decide (N l n = 0) || decide (N m n = 0)) = true := by
    intro k l m n hf
    have c := (iN.compl _ hf).2
    simp only [Matrix.cons_val] at c
    have p0 : P N 0 1 k = 0 := by simp [P, n01]
    rw [p0] at c
    have : N l m * N l n * N m n = 0 := by
      have := neg_eq_zero.1 c.symm
      exact this
    rcases mul_eq_zero.1 this with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2 <;> simp [h2]
    · simp [h1]
  have key := matching (decide (N 2 3 = 0)) (decide (N 2 4 = 0)) (decide (N 2 5 = 0))
    (decide (N 3 4 = 0)) (decide (N 3 5 = 0)) (decide (N 4 5 = 0))
    (cov 5 2 3 4 (by decide)) (cov 4 2 3 5 (by decide)) (cov 3 2 4 5 (by decide))
    (cov 2 3 4 5 (by decide))
    (tri 2 3 4 (by decide) (by decide) (by decide))
    (tri 2 3 5 (by decide) (by decide) (by decide))
    (tri 2 4 5 (by decide) (by decide) (by decide))
    (tri 3 4 5 (by decide) (by decide) (by decide))
  have fin : ∀ f : Fin 6 → Fin 6, Function.Injective f → N (f 0) (f 1) = 0 →
      N (f 2) (f 3) = 0 → N (f 4) (f 5) = 0 → False := by
    intro f hf a b c
    have e : ∀ x y, relabel N f (fun _ => 1) x y = N (f x) (f y) := fun x y => by simp [relabel]
    exact gN (Good.of_relabel hf (good_of_pairs (iN.relabel hf (by simp))
      (by rw [e]; exact a) (by rw [e]; exact b) (by rw [e]; exact c)))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at key
  rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact fin id Function.injective_id n01 a b
  · exact fin ![0, 1, 2, 4, 3, 5] (by decide) n01 a b
  · exact fin ![0, 1, 2, 5, 3, 4] (by decide) n01 a b

/-- Every hollow symmetric involution of order six has a principal block at or below the
threshold. -/
theorem good (h : Inv6 M) : Good M := by
  by_contra hg
  by_cases hn : ∀ i j, i ≠ j → M i j ≠ 0
  · exact not_bad_of_ne_zero h hn fun i j k h1 h2 h3 =>
      le_of_lt (lt_of_not_ge fun c => hg ⟨i, j, k, h1, h2, h3, c⟩)
  · push Not at hn
    obtain ⟨i, j, hij, h0⟩ := hn
    exact hg (good_of_zero h hij h0)

/-- A threshold block can be taken with nonnegative product. -/
lemma exists_nonneg (h : Inv6 M) {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ f : Fin 3 → Fin 6, Function.Injective f ∧ W M (f 0) (f 1) (f 2) = W M i j k ∧
      P M (f 0) (f 1) (f 2) = |P M i j k| := by
  by_cases hp : 0 ≤ P M i j k
  · exact ⟨![i, j, k], inj3 hij hik hjk, by simp, by simp [abs_of_nonneg hp]⟩
  · have card : ({i, j, k}ᶜ : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩]
    obtain ⟨l, m, n, hlm, hln, hmn, e⟩ := Finset.card_eq_three.1 card
    have out : ∀ a, a = l ∨ a = m ∨ a = n → a ≠ i ∧ a ≠ j ∧ a ≠ k := by
      intro a ha
      have : a ∈ ({i, j, k}ᶜ : Finset (Fin 6)) := by rw [e]; simpa using ha
      simpa using this
    have ol := out l (Or.inl rfl)
    have om := out m (Or.inr (Or.inl rfl))
    have on := out n (Or.inr (Or.inr rfl))
    have hf : Function.Injective ![i, j, k, l, m, n] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | (exfalso
           simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at hab
           first
            | exact hij hab | exact hij hab.symm | exact hik hab | exact hik hab.symm
            | exact hjk hab | exact hjk hab.symm | exact hlm hab | exact hlm hab.symm
            | exact hln hab | exact hln hab.symm | exact hmn hab | exact hmn hab.symm
            | exact ol.1 hab | exact ol.1 hab.symm | exact ol.2.1 hab | exact ol.2.1 hab.symm
            | exact ol.2.2 hab | exact ol.2.2 hab.symm | exact om.1 hab | exact om.1 hab.symm
            | exact om.2.1 hab | exact om.2.1 hab.symm | exact om.2.2 hab
            | exact om.2.2 hab.symm | exact on.1 hab | exact on.1 hab.symm
            | exact on.2.1 hab | exact on.2.1 hab.symm | exact on.2.2 hab
            | exact on.2.2 hab.symm)
    have c := h.compl _ hf
    simp only [Matrix.cons_val] at c
    refine ⟨![l, m, n], inj3 hlm hln hmn, by simpa using c.1.symm, ?_⟩
    have c2 := c.2
    simp only [Matrix.cons_val]
    rw [abs_of_neg (not_le.1 hp)]
    linear_combination c2

/-! ## The statements for matrices with orthonormal columns -/

/-- A square matrix and its transpose have the same lower bound. -/
lemma transpose_bound (A : Matrix (Fin 3) (Fin 3) ℝ) {s : ℝ} (hs : 0 < s)
    (h : ∀ y : Fin 3 → ℝ, s * ∑ i, y i ^ 2 ≤ ∑ i, (Aᵀ *ᵥ y) i ^ 2) (x : Fin 3 → ℝ) :
    s * ∑ i, x i ^ 2 ≤ ∑ i, (A *ᵥ x) i ^ 2 := by
  have inj : Function.Injective (Aᵀ).mulVec := by
    intro a b hab
    have h1 := h (a - b)
    rw [mulVec_sub, hab, sub_self] at h1
    simp only [Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero] at h1
    have h2 : ∑ i, (a - b) i ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hs) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 i (Finset.mem_univ _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 (mulVec_injective_iff_isUnit.1 inj) x
  have h1 := h y
  rw [hy] at h1
  have dual : ∑ i, x i ^ 2 = ∑ i, (A *ᵥ x) i * y i := by
    have : x ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ y := by
      conv_lhs => arg 2; rw [← hy]
      rw [dotProduct_mulVec, vecMul_transpose]
    simpa only [dotProduct, ← sq] using this
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A *ᵥ x) y
  rw [← dual] at cs
  have n0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a0 : 0 ≤ ∑ i, (A *ᵥ x) i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases n0.eq_or_lt with hz | hz
  · rw [← hz, mul_zero]; exact a0
  refine le_of_mul_le_mul_right ?_ hz
  have := mul_le_mul_of_nonneg_left h1 a0
  have := mul_le_mul_of_nonneg_left cs hs.le
  nlinarith only [‹s * (∑ i, x i ^ 2) ^ 2 ≤ _›,
    ‹(∑ i, (A *ᵥ x) i ^ 2) * (s * ∑ i, y i ^ 2) ≤ _›]

/-- The hollow involution `2 U Uᵀ - 1`. -/
def reflection (U : Matrix (Fin 6) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ := (2 : ℝ) • (U * Uᵀ) - 1

lemma reflection_inv6 {U : Matrix (Fin 6) (Fin 3) ℝ} (hU : Uᵀ * U = 1)
    (hrow : ∀ i, ∑ k, U i k ^ 2 = 1 / 2) : Inv6 (reflection U) where
  symm i j := by
    have : (U * Uᵀ) i j = (U * Uᵀ) j i := by
      simp only [mul_apply, transpose_apply, mul_comm]
    simp only [reflection, Matrix.sub_apply, Matrix.smul_apply, this, one_apply, eq_comm (a := i)]
  diag i := by
    have : (U * Uᵀ) i i = 1 / 2 := by
      rw [← hrow i]; simp only [mul_apply, transpose_apply, sq]
    simp [reflection, this]
  sq := by
    have hp : U * Uᵀ * (U * Uᵀ) = U * Uᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    unfold reflection
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
      smul_mul_smul_comm, hp]
    module

lemma transpose_norm {U : Matrix (Fin 6) (Fin 3) ℝ}
    (hrow : ∀ i, ∑ k, U i k ^ 2 = 1 / 2) {f : Fin 3 → Fin 6} (hf : Function.Injective f)
    (y : Fin 3 → ℝ) (a : ℝ) :
    ∑ i, ((U.submatrix f id)ᵀ *ᵥ y) i ^ 2
      = (1 - a) / 2 * ∑ i, y i ^ 2 + form a (reflection U (f 0) (f 1))
          (reflection U (f 0) (f 2)) (reflection U (f 1) (f 2)) y / 2 := by
  have off : ∀ i j, i ≠ j → reflection U (f i) (f j) = 2 * ∑ k, U (f i) k * U (f j) k := by
    intro i j hij
    simp [reflection, mul_apply, one_apply, hf.ne hij]
  rw [off 0 1 (by decide), off 0 2 (by decide), off 1 2 (by decide)]
  have r0 := hrow (f 0)
  have r1 := hrow (f 1)
  have r2 := hrow (f 2)
  simp only [form, mulVec, dotProduct, transpose_apply, submatrix_apply, id, Fin.sum_univ_three]
    at r0 r1 r2 ⊢
  linear_combination (y 0 ^ 2) * r0 + (y 1 ^ 2) * r1 + (y 2 ^ 2) * r2

/-- **Sharp bound.** Some three rows form a matrix whose squared least singular value is at
least `(1 - sin (π / 5)) / 2`. -/
theorem exists_good_rows (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1)
    (hrow : ∀ i, ∑ k, U i k ^ 2 = 1 / 2) :
    ∃ f : Fin 3 → Fin 6, Function.Injective f ∧ ∀ x : Fin 3 → ℝ,
      (1 - Real.sin (Real.pi / 5)) / 2 * ∑ i, x i ^ 2
        ≤ ∑ i, (U.submatrix f id *ᵥ x) i ^ 2 := by
  have h := reflection_inv6 hU hrow
  obtain ⟨i, j, k, hij, hik, hjk, hg⟩ := good h
  obtain ⟨f, hf, eW, eP⟩ := exists_nonneg h hij hik hjk
  have ha0 := aa_pos
  have ha1 : aa < 1 := by linarith [aa_bounds.2]
  refine ⟨f, hf, transpose_bound _ (s := (1 - aa) / 2) (by linarith) fun y => ?_⟩
  have det : 0 ≤ det3 aa (reflection U (f 0) (f 1)) (reflection U (f 0) (f 2))
      (reflection U (f 1) (f 2)) := by
    rw [← eW, ← eP] at hg
    have := mul_le_mul_of_nonneg_left hg ha0.le
    have e : ∀ p : ℝ, aa * (aa ^ 2 + 2 * p / aa) = aa ^ 3 + 2 * p := fun p => by field_simp
    rw [e] at this
    unfold W P at this
    unfold det3
    linarith only [this]
  have nb := h.norm_bound hf
  unfold W at nb
  have W1 : reflection U (f 0) (f 1) ^ 2 + reflection U (f 0) (f 2) ^ 2
      + reflection U (f 1) (f 2) ^ 2 ≤ 1 := by
    linarith only [nb, abs_nonneg (P (reflection U) (f 0) (f 1) (f 2))]
  rw [transpose_norm hrow hf y aa]
  linarith only [form_nonneg W1 det y]

/-- If no two rows are orthogonal, the bound can be strictly improved. -/
theorem exists_better_rows (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1)
    (hrow : ∀ i, ∑ k, U i k ^ 2 = 1 / 2) (hne : ∀ i j, i ≠ j → ∑ k, U i k * U j k ≠ 0) :
    ∃ f : Fin 3 → Fin 6, Function.Injective f ∧ ∃ t : ℝ,
      (1 - Real.sin (Real.pi / 5)) / 2 < t ∧ ∀ x : Fin 3 → ℝ,
        t * ∑ i, x i ^ 2 ≤ ∑ i, (U.submatrix f id *ᵥ x) i ^ 2 := by
  have h := reflection_inv6 hU hrow
  have hn : ∀ i j, i ≠ j → reflection U i j ≠ 0 := by
    intro i j hij
    have : reflection U i j = 2 * ∑ k, U i k * U j k := by
      simp [reflection, mul_apply, one_apply, hij]
    rw [this]
    exact mul_ne_zero two_ne_zero (hne i j hij)
  have nb' : ¬ Bad (reflection U) := not_bad_of_ne_zero h hn
  unfold Bad at nb'
  push Not at nb'
  obtain ⟨i, j, k, hij, hik, hjk, hg⟩ := nb'
  obtain ⟨f, hf, eW, eP⟩ := exists_nonneg h hij hik hjk
  have ha0 := aa_pos
  have ha1 : aa < 1 := by linarith [aa_bounds.2]
  have det : 0 < det3 aa (reflection U (f 0) (f 1)) (reflection U (f 0) (f 2))
      (reflection U (f 1) (f 2)) := by
    rw [← eW, ← eP] at hg
    have := mul_lt_mul_of_pos_left hg ha0
    have e : ∀ p : ℝ, aa * (aa ^ 2 + 2 * p / aa) = aa ^ 3 + 2 * p := fun p => by field_simp
    rw [e] at this
    unfold W P at this
    unfold det3
    linarith only [this]
  have nb := h.norm_bound hf
  unfold W at nb
  have W1 : reflection U (f 0) (f 1) ^ 2 + reflection U (f 0) (f 2) ^ 2
      + reflection U (f 1) (f 2) ^ 2 ≤ 1 := by
    linarith only [nb, abs_nonneg (P (reflection U) (f 0) (f 1) (f 2))]
  obtain ⟨e, e0, he⟩ := form_pos_margin W1 det
  refine ⟨f, hf, (1 - (aa - e)) / 2, show (1 - aa) / 2 < _ by linarith,
    transpose_bound _ (by linarith) fun y => ?_⟩
  rw [transpose_norm hrow hf y (aa - e)]
  linarith only [he y]

/-! ## The attaining matrix -/

/-- A matrix attaining the constant, in terms of `h = 1/√2` and the unit vector `(α, β)`. -/
def extremal (h α β : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  !![h * α, 0, -(h * β);
     h * β, 0, h * α;
     -(h * h), h * h, 0;
     h * h, h * h, 0;
     0, -(h * h), h * h;
     0, h * h, h * h]

set_option maxHeartbeats 1000000 in
/-- **Attainment.** Some admissible matrix has no three rows doing better. -/
theorem attained : ∃ U : Matrix (Fin 6) (Fin 3) ℝ, Uᵀ * U = 1 ∧
    (∀ i, ∑ k, U i k ^ 2 = 1 / 2) ∧
    ∀ f : Fin 3 → Fin 6, Function.Injective f → ∃ x : Fin 3 → ℝ, x ≠ 0 ∧
      ∑ i, (U.submatrix f id *ᵥ x) i ^ 2
        ≤ (1 - Real.sin (Real.pi / 5)) / 2 * ∑ i, x i ^ 2 := by
  obtain ⟨hc, hc'⟩ := cc_bounds
  obtain ⟨hr, hr'⟩ := rs_bounds
  obtain ⟨hd, hd'⟩ := sq_bounds
  have ha0 := aa_pos
  set h : ℝ := √(1 / 2) with hh
  set α : ℝ := √((1 + cc) / 2) with hα
  set β : ℝ := √((1 - cc) / 2) with hβ
  have h2 : h ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have α2 : α ^ 2 = (1 + cc) / 2 := Real.sq_sqrt (by linarith)
  have β2 : β ^ 2 = (1 - cc) / 2 := Real.sq_sqrt (by linarith)
  have αβ : α * β = rs / 2 := by
    refine (pow_left_inj₀ (by positivity) (by linarith) two_ne_zero).1 ?_
    rw [mul_pow, α2, β2, div_pow, rs_sq]; ring
  have h3 : h ^ 3 = h / 2 := by rw [pow_succ, h2]; ring
  have h4 : h ^ 4 = 1 / 4 := by
    rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, h2]; norm_num
  set U := extremal h α β with hUdef
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hUdef, extremal, mul_apply, transpose_apply, Fin.sum_univ_six, of_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, one_apply, Fin.reduceEq,
        ite_true, ite_false] <;>
      (try ring_nf) <;> (try simp only [h2, h4, α2, β2]) <;> (try ring)
  have hrow : ∀ i, ∑ k, U i k ^ 2 = 1 / 2 := by
    intro i
    fin_cases i <;>
      simp only [hUdef, extremal, Fin.sum_univ_three, of_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val] <;>
      (try ring_nf) <;> (try simp only [h2, h4, α2, β2]) <;> (try ring)
  refine ⟨U, hU, hrow, fun f hf => ?_⟩
  have inv := reflection_inv6 hU hrow
  -- the determinant of `a + M_S` is never positive
  set M := reflection U with hM
  have off : ∀ i j, i ≠ j → M i j = 2 * ∑ k, U i k * U j k := by
    intro i j hij
    simp [hM, reflection, mul_apply, one_apply, hij]
  set A := h * α with hA
  set B := h * β with hB
  have A2 : A ^ 2 = (1 + cc) / 4 := by rw [hA, mul_pow, h2, α2]; ring
  have B2 : B ^ 2 = (1 - cc) / 4 := by rw [hB, mul_pow, h2, β2]; ring
  have AB : A * B = rs / 4 := by
    rw [hA, hB, show h * α * (h * β) = h ^ 2 * (α * β) by ring, h2, αβ]; ring
  have entries : M 0 1 = 0 ∧ M 0 2 = -A ∧ M 0 3 = A ∧ M 0 4 = -B ∧ M 0 5 = -B ∧ M 1 2 = -B ∧
      M 1 3 = B ∧ M 1 4 = A ∧ M 1 5 = A ∧ M 2 3 = 0 ∧ M 2 4 = -(1 / 2) ∧ M 2 5 = 1 / 2 ∧
      M 3 4 = -(1 / 2) ∧ M 3 5 = 1 / 2 ∧ M 4 5 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [off _ _ (by decide)] <;>
      simp only [hUdef, extremal, Fin.sum_univ_three, of_apply, Matrix.cons_val, hA, hB] <;>
      (try ring_nf) <;> (try simp only [h2, h3, h4]) <;> (try ring)
  obtain ⟨m01, m02, m03, m04, m05, m12, m13, m14, m15, m23, m24, m25, m34, m35, m45⟩ := entries
  have sorted : ∀ i j k : Fin 6, i < j → j < k →
      det3 aa (M i j) (M i k) (M j k) ≤ 0 := by
    intro i j k hij hjk
    have pair : ∀ W : ℝ, aa ^ 2 ≤ W → aa ^ 3 - aa * W ≤ 0 := fun W hW => by
      have := mul_le_mul_of_nonneg_left hW ha0.le
      nlinarith only [this]
    have wp : aa ^ 2 ≤ (1 + cc) / 2 := by linarith
    have wm : aa ^ 2 ≤ (1 - cc) / 2 := le_of_eq (by unfold cc; ring)
    have half : aa ^ 2 ≤ 1 / 2 := by linarith
    have crossP : aa ^ 3 - aa * (3 / 4) + rs / 4 = 0 := by unfold rs; ring
    have crossM : aa ^ 3 - aa * (3 / 4) - rs / 4 ≤ 0 := by linarith
    unfold det3
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      fin_cases k <;> (try exact absurd hjk (by decide)) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, m01, m02, m03, m04, m05, m12, m13,
        m14, m15, m23, m24, m25, m34, m35, m45] <;>
      (try ring_nf) <;> (try simp only [A2, B2, AB, show B * A = rs / 4 by rw [mul_comm, AB]]) <;>
      linarith only [pair _ wp, pair _ wm, pair _ half, crossP, crossM]
  have all : det3 aa (M (f 0) (f 1)) (M (f 0) (f 2)) (M (f 1) (f 2)) ≤ 0 := by
    have key : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
        det3 aa (M i j) (M i k) (M j k) ≤ 0 := by
      intro i j k h1 h2 h3
      have s1 : ∀ x y z, det3 aa x y z = det3 aa x z y := fun x y z => by unfold det3; ring
      have s2 : ∀ x y z, det3 aa x y z = det3 aa y x z := fun x y z => by unfold det3; ring
      rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
        rcases lt_or_gt_of_ne h3 with c | c
      · exact sorted i j k a c
      · have := sorted i k j b c
        rwa [inv.symm k j, s2] at this
      · exact absurd (a.trans c) (not_lt.2 b.le)
      · have := sorted k i j b a
        rwa [inv.symm k i, inv.symm k j, s1, s2] at this
      · have := sorted j i k a b
        rwa [inv.symm j i, s1] at this
      · exact absurd (b.trans c) (not_lt.2 a.le)
      · have := sorted j k i c b
        rwa [inv.symm j i, inv.symm k i, s2, s1] at this
      · have := sorted k j i c a
        rwa [inv.symm k j, inv.symm k i, inv.symm j i, s1, s2, s1] at this
    exact key _ _ _ (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
  set C := U.submatrix f id with hC
  set s := (1 - aa) / 2 with hs
  have detC : (C * Cᵀ - s • 1).det ≤ 0 := by
    have e : C * Cᵀ - s • 1 = (1 / 2 : ℝ) •
        !![aa, M (f 0) (f 1), M (f 0) (f 2);
           M (f 0) (f 1), aa, M (f 1) (f 2);
           M (f 0) (f 2), M (f 1) (f 2), aa] := by
      have off' : ∀ i j, i ≠ j → ∑ k, U (f i) k * U (f j) k = M (f i) (f j) / 2 := by
        intro i j hij
        rw [off _ _ (hf.ne hij)]; ring
      have dg : ∀ i, ∑ k, U (f i) k * U (f i) k = 1 / 2 := fun i => by
        simp only [← sq]; exact hrow _
      ext i j
      have e1 : (C * Cᵀ) i j = ∑ k, U (f i) k * U (f j) k := by
        simp [hC, mul_apply]
      rw [Matrix.sub_apply, e1]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.smul_apply, one_apply, smul_eq_mul,
          of_apply, Matrix.cons_val, Fin.reduceEq, ite_true, ite_false, dg, off' 0 1 (by decide),
          off' 0 2 (by decide), off' 1 2 (by decide), off' 1 0 (by decide),
          off' 2 0 (by decide), off' 2 1 (by decide), inv.symm (f 1) (f 0),
          inv.symm (f 2) (f 0), inv.symm (f 2) (f 1), hs] <;> ring
    rw [e, det_smul, Fintype.card_fin, det_fin_three]
    simp only [of_apply, Matrix.cons_val]
    unfold det3 at all
    linear_combination (1 / 8 : ℝ) * all
  have detC' : (Cᵀ * C - s • 1).det ≤ 0 := by
    have key : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, (X - s • 1).det = -(X.charpoly.eval s) := by
      intro X
      rw [eval_charpoly, ← neg_sub, det_neg, Fintype.card_fin]
      have : (scalar (Fin 3)) s = s • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [smul_one_eq_diagonal]; rfl
      rw [this]; ring
    rw [key, charpoly_mul_comm, ← key]
    exact detC
  by_contra hcon
  push Not at hcon
  have pd : (Cᵀ * C - s • 1).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      simp only [conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, star_trivial, mul_apply,
        transpose_apply, one_apply, mul_comm, eq_comm (a := j)]
    · have h1 := hcon x hx
      have e : star x ⬝ᵥ ((Cᵀ * C - s • 1) *ᵥ x)
          = ∑ i, (C *ᵥ x) i ^ 2 - s * ∑ i, x i ^ 2 := by
        rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
          ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, smul_eq_mul]
        simp only [dotProduct, ← sq]
      rw [e]
      exact sub_pos.2 h1
  exact absurd pd.det_pos (not_lt.2 detC')

end GTZSixRows
