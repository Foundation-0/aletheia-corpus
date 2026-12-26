/- Reading edition
Establishes composition and monotonicity laws for exponential towers and their iterates,
then develops arithmetic rules for bounding natural numbers and real absolute values.
-/

import P.AdditionalResults.T.TowerBoundReductionHypotheses

set_option autoImplicit false
namespace GrowthBounds

theorem slotDegree_eq_head_add (k x : ℕ) : slotDegree k x = PfaffianCounting.slotDegree k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [slotDegree, PfaffianCounting.slotDegree, ih]
theorem tower_succ2 (k x : ℕ) : slotDegree (k + 1) x = 2 ^ slotDegree k x := rfl
theorem tower_comp (a b x : ℕ) : slotDegree a (slotDegree b x) = slotDegree (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [tower_succ2, ih, Nat.add_right_comm, tower_succ2]
theorem tower_mono_height {a b : ℕ} (h : a ≤ b) (x : ℕ) : slotDegree a x ≤ slotDegree b x :=
  monotone_nat_of_le_succ (f := fun k => slotDegree k x) (fun _ => Nat.lt_two_pow_self.le) h
theorem exponent_le_slotDegree (k x : ℕ) : x ≤ slotDegree k x := tower_mono_height (Nat.zero_le k) x
theorem tower_mono_base (k : ℕ) {x y : ℕ} (h : x ≤ y) : slotDegree k x ≤ slotDegree k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih
theorem E_succ (k R : ℕ) : E (k + 1) R = slotDegree (E k R) (E k R) := rfl
theorem E_zero (R : ℕ) : E 0 R = R := rfl
theorem E_comp (a b R : ℕ) : E a (E b R) = E (a + b) R := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [E_succ, ih, Nat.add_right_comm, E_succ]
theorem E_mono_index {a b : ℕ} (h : a ≤ b) (R : ℕ) : E a R ≤ E b R :=
  monotone_nat_of_le_succ (f := fun k => E k R) (fun _ => exponent_le_slotDegree _ _) h
theorem le_E (k R : ℕ) : R ≤ E k R := E_mono_index (Nat.zero_le k) R
theorem E_mono (k : ℕ) {R R' : ℕ} (h : R ≤ R') : E k R ≤ E k R' := by
  induction k with
  | zero => exact h
  | succ k ih => exact (tower_mono_height ih _).trans (tower_mono_base _ ih)
theorem ScaleAtLeast65536.mono {R R' : ℕ} (h : ScaleAtLeast65536 R) (h' : R ≤ R') : ScaleAtLeast65536 R' := le_trans h h'
theorem ScaleAtLeast65536.E {R : ℕ} (h : ScaleAtLeast65536 R) (k : ℕ) : ScaleAtLeast65536 (E k R) := h.mono (le_E k R)
theorem up {a j k R : ℕ} (h : a ≤ E j R) (hjk : j ≤ k := by norm_num) : a ≤ E k R := h.trans (E_mono_index hjk R)
theorem le_E_of_le {a R : ℕ} (k : ℕ) (h : a ≤ R) : a ≤ E k R := h.trans (le_E k R)
theorem real_le_E_of_le_E {x : ℝ} {j k R : ℕ} (h : x ≤ E j R) (hjk : j ≤ k := by norm_num) : x ≤ E k R :=
  h.trans (Nat.cast_le.2 (E_mono_index hjk R))
theorem real_le_E_of_le_base {x : ℝ} {R : ℕ} (k : ℕ) (h : x ≤ R) : x ≤ E k R := h.trans (Nat.cast_le.2 (le_E k R))

def Le (j R a : ℕ) : Prop := ScaleAtLeast65536 R → a ≤ slotDegree j R
theorem square_le_bound {x : ℕ} (h : ScaleAtLeast65536 x) : x * x ≤ 2 ^ x := by
  have h4 : 4 ≤ x := le_trans (by norm_num) h
  clear h
  induction x, h4 using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem ScaleAtLeast65536.slotDegree {R : ℕ} (h : ScaleAtLeast65536 R) (j : ℕ) : ScaleAtLeast65536 (slotDegree j R) := h.mono (exponent_le_slotDegree j R)
namespace Le
variable {j R a b : ℕ}
theorem pairSub (h : a ≤ R) : Le j R a := fun _ => h.trans (exponent_le_slotDegree j R)
theorem discriminant_estimates_le_bound (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (exponent_le_slotDegree j R)
theorem of_nat2 (h : a ≤ 65536) : Le j R a := discriminant_estimates_le_bound h
theorem of_le2 (h : a ≤ b) (hb : Le j R b) : Le j R a := fun hR => h.trans (hb hR)
theorem mono {k : ℕ} (h : Le j R a) (hjk : j ≤ k := by norm_num) : Le k R a := fun hR => (h hR).trans (tower_mono_height hjk R)
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans (square_le_bound (hR.slotDegree j))
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR => by
  have h1 := ha hR; have h2 := hb hR; have h3 := square_le_bound (hR.slotDegree j); have h4 : 65536 ≤ slotDegree j R := hR.slotDegree j
  rw [tower_succ2]; nlinarith
theorem pow (ha : Le j R a) (hb : Le j R b) : Le (j + 2) R (a ^ b) := fun hR => by
  calc a ^ b ≤ (2 ^ slotDegree j R) ^ b := Nat.pow_le_pow_left ((ha hR).trans Nat.lt_two_pow_self.le) b
    _ = 2 ^ (slotDegree j R * b) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ slotDegree (j + 1) R := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (hb hR)).trans (square_le_bound (hR.slotDegree j)))
theorem factorial3 (ha : Le j R a) : Le (j + 2) R a.factorial := (ha.pow ha).of_le2 a.factorial_le_pow
theorem max (ha : Le j R a) (hb : Le j R b) : Le j R (max a b) := fun hR => max_le (ha hR) (hb hR)
theorem sub2 (ha : Le j R a) : Le j R (a - b) := ha.of_le2 (Nat.sub_le _ _)
theorem sum2 {ι : Type} {s : Finset ι} {f : ι → ℕ} (hs : Le j R s.card) (hf : ∀ i ∈ s, Le j R (f i)) :
    Le (j + 1) R (∑ i ∈ s, f i) := fun hR =>
  (Finset.sum_le_card_nsmul s f _ fun i hi => hf i hi hR).trans
    ((Nat.mul_le_mul_right _ (hs hR)).trans (square_le_bound (hR.slotDegree j)))
end Le
theorem le_E_succ_of_Le {k R a : ℕ} (hR : ScaleAtLeast65536 R) (h : Le 99 (E k R) a) : a ≤ E (k + 1) R :=
  (h (hR.E k)).trans (tower_mono_height (le_trans (by norm_num) (hR.E k)) _)
theorem le_E_one_of_Le {R a : ℕ} (hR : ScaleAtLeast65536 R) (h : Le 99 R a) : a ≤ E 1 R := le_E_succ_of_Le (k := 0) hR h
theorem ultrafilterProd {R n : ℕ} (hR : ScaleAtLeast65536 R) (hn : n ≤ R) : slotDegree (99 * n) R ≤ E 2 R :=
  (tower_mono_height (le_E_one_of_Le hR ((Le.mul Le.discriminant_estimates_le_bound (Le.pairSub hn) : Le 1 R _).mono)) R).trans (tower_mono_base _ (le_E 1 R))

def AbsLe (j R : ℕ) (x : ℝ) : Prop := ∃ a : ℕ, |x| ≤ a ∧ Le j R a
namespace AbsLe
variable {j R b : ℕ} {x y : ℝ}
theorem pairSub (h0 : 0 ≤ x) (h : x ≤ R) : AbsLe j R x := ⟨R, by rwa [abs_of_nonneg h0], Le.pairSub le_rfl⟩
theorem discriminant_estimates_le_bound (h : |x| ≤ 65536 := by norm_num) : AbsLe j R x := ⟨65536, by exact_mod_cast h, Le.discriminant_estimates_le_bound⟩
theorem splitting_map (h : Le j R b) : AbsLe j R b := ⟨b, (Nat.abs_cast b).le, h⟩
theorem of_le2 (h : |x| ≤ |y|) (hy : AbsLe j R y) : AbsLe j R x := let ⟨a, h1, h2⟩ := hy; ⟨a, h.trans h1, h2⟩
theorem mono {k : ℕ} (h : AbsLe j R x) (hjk : j ≤ k := by norm_num) : AbsLe k R x :=
  let ⟨a, h1, h2⟩ := h; ⟨a, h1, h2.mono hjk⟩
theorem add (hx : AbsLe j R x) (hy : AbsLe j R y) : AbsLe (j + 1) R (x + y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a + b, (abs_add_le _ _).trans (by push_cast; linarith), h2.add h4⟩
theorem mul (hx : AbsLe j R x) (hy : AbsLe j R y) : AbsLe (j + 1) R (x * y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a * b, by rw [abs_mul]; push_cast; gcongr, h2.mul h4⟩
theorem pow (hx : AbsLe j R x) (hb : Le j R b) : AbsLe (j + 2) R (x ^ b) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨a ^ b, by rw [abs_pow]; push_cast; gcongr, h2.pow hb⟩
theorem max (hx : AbsLe j R x) (hy : AbsLe j R y) : AbsLe j R (max x y) := by
  rcases max_choice x y with h | h <;> rwa [h]
theorem abs2 (hx : AbsLe j R x) : AbsLe j R |x| := hx.of_le2 (abs_abs x).le
theorem exp (hx : AbsLe j R x) : AbsLe (j + 2) R (Real.exp x) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨3 ^ a, by
    rw [Real.abs_exp]; push_cast
    calc Real.exp x ≤ Real.exp (a * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact (le_abs_self x).trans h1)
      _ = Real.exp 1 ^ a := Real.exp_nat_mul 1 a
      _ ≤ 3 ^ a := by gcongr; exact (Real.exp_one_lt_d9.trans (by norm_num)).le, Le.pow Le.discriminant_estimates_le_bound h2⟩
theorem nat_ceil_le (hx : AbsLe j R x) : Le j R ⌈x⌉₊ :=
  let ⟨_, h1, h2⟩ := hx; h2.of_le2 (Nat.ceil_le.2 ((le_abs_self x).trans h1))
end AbsLe
theorem real_le_E_succ_of_abs_le {k R : ℕ} {x : ℝ} (hR : ScaleAtLeast65536 R) (h : AbsLe 99 (E k R) x) : x ≤ E (k + 1) R :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self x).trans h1).trans (Nat.cast_le.2 (le_E_succ_of_Le hR h2))

example {R a b : ℕ} (hR : ScaleAtLeast65536 R) (ha : a ≤ R) (hb : b ≤ E 3 R) : (a + 2) ^ b * b.factorial + 7 ≤ E 5 R := by
  have ha := le_E_of_le 4 ha
  have hb : b ≤ E 4 R := up hb
  refine le_E_succ_of_Le hR ?_
  repeat' first | exact Le.pairSub ha | exact Le.pairSub hb | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3

theorem Good.hundred_le_lam {g M b : ℕ} (h : Good g M b) : ScaleAtLeast65536 b :=
  le_trans (le_trans (show 65536 ≤ slotDegree 2 4 from le_rfl) ((tower_mono_base 2 (by omega)).trans (tower_mono_height (by norm_num) _)))
    (h.low.trans h.le.1)
theorem Good.le_bound {g M b : ℕ} (h : Good g M b) : g ≤ b :=
  (Nat.le_add_right g 8).trans ((exponent_le_slotDegree 3 _).trans (h.low.trans h.le.1))
theorem Good.scaled_adjoint_product_nonneg {g M b : ℕ} (h : Good g M b) : 0 < M := h.grading_rep.1

end GrowthBounds
