/- Reading edition
Develops arithmetic rules for bounds by iterated powers of two and controls repeated
applications of towers with an additive offset.
-/

import P.AdditionalResults.E.ExplicitProjectiveDynamicsBounds
set_option autoImplicit false

namespace SupplementaryConsequences
def ScaleAtLeast65536 (R : ℕ) : Prop := 65536 ≤ R
theorem slotDegree_succ (k x : ℕ) : slotDegree (k + 1) x = 2 ^ slotDegree k x := rfl
theorem slotDegree_comp (a b x : ℕ) : slotDegree a (slotDegree b x) = slotDegree (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [slotDegree_succ, ih, Nat.add_right_comm, slotDegree_succ]
theorem slotDegree_mono2 {a b : ℕ} (h : a ≤ b) (x : ℕ) : slotDegree a x ≤ slotDegree b x :=
  monotone_nat_of_le_succ (f := fun k => slotDegree k x) (fun _ => Nat.lt_two_pow_self.le) h
theorem exponent_le_slotDegree (k x : ℕ) : x ≤ slotDegree k x := slotDegree_mono2 (Nat.zero_le k) x
theorem tower_mono_base (k : ℕ) {x y : ℕ} (h : x ≤ y) : slotDegree k x ≤ slotDegree k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih
theorem ScaleAtLeast65536.mono {R otherBound : ℕ} (h : ScaleAtLeast65536 R) (h2 : R ≤ otherBound) : ScaleAtLeast65536 otherBound := le_trans h h2
def Le (j R a : ℕ) : Prop := ScaleAtLeast65536 R → a ≤ slotDegree j R
theorem succ_sq_le_twice_width_mul {x : ℕ} (h : ScaleAtLeast65536 x) : x * x ≤ 2 ^ x := by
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
theorem mono {k : ℕ} (h : Le j R a) (hjk : j ≤ k := by norm_num) : Le k R a := fun hR => (h hR).trans (slotDegree_mono2 hjk R)
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans (succ_sq_le_twice_width_mul (hR.slotDegree j))
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR => by
  have h1 := ha hR; have h2 := hb hR; have h3 := succ_sq_le_twice_width_mul (hR.slotDegree j); have h4 : 65536 ≤ slotDegree j R := hR.slotDegree j
  rw [slotDegree_succ]; nlinarith
theorem pow (ha : Le j R a) (hb : Le j R b) : Le (j + 2) R (a ^ b) := fun hR => by
  calc a ^ b ≤ (2 ^ slotDegree j R) ^ b := Nat.pow_le_pow_left ((ha hR).trans Nat.lt_two_pow_self.le) b
    _ = 2 ^ (slotDegree j R * b) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ slotDegree (j + 1) R := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (hb hR)).trans (succ_sq_le_twice_width_mul (hR.slotDegree j)))
theorem factorial3 (ha : Le j R a) : Le (j + 2) R a.factorial := (ha.pow ha).of_le2 a.factorial_le_pow
theorem max (ha : Le j R a) (hb : Le j R b) : Le j R (max a b) := fun hR => max_le (ha hR) (hb hR)
theorem sub2 (ha : Le j R a) : Le j R (a - b) := ha.of_le2 (Nat.sub_le _ _)
theorem sum2 {ι : Type} {s : Finset ι} {f : ι → ℕ} (hs : Le j R s.card) (hf : ∀ i ∈ s, Le j R (f i)) :
    Le (j + 1) R (∑ i ∈ s, f i) := fun hR =>
  (Finset.sum_le_card_nsmul s f _ fun i hi => hf i hi hR).trans
    ((Nat.mul_le_mul_right _ (hs hR)).trans (succ_sq_le_twice_width_mul (hR.slotDegree j)))
end Le
def AbsLeBoundedNat (j R : ℕ) (x : ℝ) : Prop := ∃ a : ℕ, |x| ≤ a ∧ Le j R a
namespace AbsLeBoundedNat
variable {j R b : ℕ} {x y : ℝ}
theorem pairSub (h0 : 0 ≤ x) (h : x ≤ R) : AbsLeBoundedNat j R x := ⟨R, by rwa [abs_of_nonneg h0], Le.pairSub le_rfl⟩
theorem discriminant_estimates_le_bound (h : |x| ≤ 65536 := by norm_num) : AbsLeBoundedNat j R x := ⟨65536, by exact_mod_cast h, Le.discriminant_estimates_le_bound⟩
theorem splitting_map (h : Le j R b) : AbsLeBoundedNat j R b := ⟨b, (Nat.abs_cast b).le, h⟩
theorem of_le2 (h : |x| ≤ |y|) (hy : AbsLeBoundedNat j R y) : AbsLeBoundedNat j R x := let ⟨a, h1, h2⟩ := hy; ⟨a, h.trans h1, h2⟩
theorem mono {k : ℕ} (h : AbsLeBoundedNat j R x) (hjk : j ≤ k := by norm_num) : AbsLeBoundedNat k R x :=
  let ⟨a, h1, h2⟩ := h; ⟨a, h1, h2.mono hjk⟩
theorem add (hx : AbsLeBoundedNat j R x) (hy : AbsLeBoundedNat j R y) : AbsLeBoundedNat (j + 1) R (x + y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a + b, (abs_add_le _ _).trans (by push_cast; linarith), h2.add h4⟩
theorem mul (hx : AbsLeBoundedNat j R x) (hy : AbsLeBoundedNat j R y) : AbsLeBoundedNat (j + 1) R (x * y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a * b, by rw [abs_mul]; push_cast; gcongr, h2.mul h4⟩
theorem pow (hx : AbsLeBoundedNat j R x) (hb : Le j R b) : AbsLeBoundedNat (j + 2) R (x ^ b) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨a ^ b, by rw [abs_pow]; push_cast; gcongr, h2.pow hb⟩
theorem max (hx : AbsLeBoundedNat j R x) (hy : AbsLeBoundedNat j R y) : AbsLeBoundedNat j R (max x y) := by
  rcases max_choice x y with h | h <;> rwa [h]
theorem abs2 (hx : AbsLeBoundedNat j R x) : AbsLeBoundedNat j R |x| := hx.of_le2 (abs_abs x).le
theorem exp (hx : AbsLeBoundedNat j R x) : AbsLeBoundedNat (j + 2) R (Real.exp x) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨3 ^ a, by
    rw [Real.abs_exp]; push_cast
    calc Real.exp x ≤ Real.exp (a * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact (le_abs_self x).trans h1)
      _ = Real.exp 1 ^ a := Real.exp_nat_mul 1 a
      _ ≤ 3 ^ a := by gcongr; exact (Real.exp_one_lt_d9.trans (by norm_num)).le, Le.pow Le.discriminant_estimates_le_bound h2⟩
theorem natCeil3 (hx : AbsLeBoundedNat j R x) : Le j R ⌈x⌉₊ :=
  let ⟨_, h1, h2⟩ := hx; h2.of_le2 (Nat.ceil_le.2 ((le_abs_self x).trans h1))
end AbsLeBoundedNat

def T (k x : ℕ) : ℕ := slotDegree k (x + 65536)
theorem large_T (k x : ℕ) : ScaleAtLeast65536 (T k x) := (Nat.le_add_left _ _).trans (exponent_le_slotDegree k _)
theorem self_le_T (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (exponent_le_slotDegree k _)
theorem T_mono {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (slotDegree_mono2 h _).trans (tower_mono_base _ (Nat.add_le_add_right h' _))
theorem le_T_of_le_T {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (T_mono hjk hxy)
theorem le_tower3 {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (self_le_T k x)
theorem boostedConfig {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  le_T_of_le_T ((h (large_T k x)).trans_eq (slotDegree_comp j k _)) hn le_rfl
theorem le_tower_of_absBound {a : ℝ} {n x : ℕ} (j k : ℕ) (h : AbsLeBoundedNat j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self a).trans h1).trans (Nat.cast_le.2 (boostedConfig j k h2 hn))
theorem Le.T {j R a : ℕ} (k : ℕ) (h : Le j R a) : Le (k + (j + 1)) R (T k a) := fun hR =>
  (tower_mono_base k ((h.add Le.discriminant_estimates_le_bound) hR)).trans_eq (slotDegree_comp _ _ _)
theorem T_comp_le {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x := boostedConfig (j + (0 + 1)) k ((Le.pairSub h).T j)
theorem iterate_T_le_T (j n x : ℕ) : (T j)^[n] x ≤ T ((j + 1) * n) x := by
  induction n with
  | zero => exact self_le_T _ _
  | succ n ih => rw [Function.iterate_succ_apply']; exact le_T_of_le_T (T_comp_le ih) (le_of_eq (by ring))
theorem base_add_height_le_tower (k x : ℕ) : x + k ≤ slotDegree k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)
theorem T_le_tower_one (k x : ℕ) : T k x ≤ slotDegree (k + x + 4) 1 := by
  rw [← slotDegree_comp, ← slotDegree_comp, T, add_comm]
  exact tower_mono_base _ (base_add_height_le_tower x _)

example {x a b : ℕ} (ha : a ≤ x) (hb : b ≤ T 3 x) : (a + 2) ^ b * b.factorial + 7 ≤ T 20 x := by
  have ha := le_tower3 3 ha
  refine boostedConfig 9 3 ?_
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3

end SupplementaryConsequences
