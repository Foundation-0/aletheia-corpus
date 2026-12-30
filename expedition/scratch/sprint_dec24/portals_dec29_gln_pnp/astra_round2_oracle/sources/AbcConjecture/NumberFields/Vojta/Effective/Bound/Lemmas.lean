module
public import AbcConjecture.NumberFields.Vojta.Effective.Bound

@[expose] public section

namespace AbcNumberFields.V.EffectiveHeightInequalities
variable {G G' : ℕ → ℕ}

namespace Good

theorem add_two_le (h : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem lt (h : Good G) (b : ℕ) : b < G b := by have := h.add_two_le b; omega

theorem add_le_iterate (h : Good G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.lt (G^[i] b); omega

theorem le_iterate (h : Good G) (i b : ℕ) : b ≤ G^[i] b := le_trans (Nat.le_add_right _ _) (h.add_le_iterate i b)

theorem iterate_le (h : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.le_iterate k b'))

theorem up (h : Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b := hx.trans (h.iterate_le hij le_rfl)

theorem pow_add_two_le (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem pow_le (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  h.pow_add_two_le (by omega) (by omega)

theorem two_pow_le (h : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : 2 ^ x ≤ G^[i + 1] b :=
  h.pow_add_two_le (by omega) (by omega)

theorem mul_le (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (h.pow_add_two_le (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem add_le (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (h.pow_add_two_le (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem factorial_le (h : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.pow_le hx hx)

theorem apply_le (h : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem iterate_apply_le (h : Good G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.iterate_le le_rfl hx

theorem thousand_le (h : Good G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num) (h.pow_add_two_le (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.pow_add_two_le (i := 1) (b := b) (x := 6) (y := 6) (by omega) (by omega))

theorem billion_le (h : Good G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.pow_le (le_trans (by norm_num) (h.thousand_le b)) (le_trans (by norm_num) (h.thousand_le b))

theorem iterate (h : Good G) {i : ℕ} (hi : 0 < i) : Good G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.iterate_le (i := 1) hi le_rfl)⟩

theorem iterate_le_jump (h : Good G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jump G b := h.iterate_le hn le_rfl

theorem level_le_jump (h : Good G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ jump G b :=
  h.iterate_le_jump (h.up (h.pow_le (le_trans (by norm_num) (h.thousand_le b))
    (le_trans (by omega) (h.thousand_le b))) (by norm_num))

theorem le_jump (h : Good G) (b : ℕ) : G b ≤ jump G b := h.level_le_jump (i := 0) (by norm_num) b

theorem jump (h : Good G) : Good (jump G) :=
  ⟨fun _ _ hb => h.iterate_le (h.iterate_le le_rfl hb) hb, fun b => (h.2 b).trans (h.le_jump b)⟩

theorem jumps (h : Good G) (i : ℕ) : Good (EffectiveHeightInequalities.jump^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.jump

theorem jumps_le (h : Good G) (i j b : ℕ) : EffectiveHeightInequalities.jump^[i] G b ≤ EffectiveHeightInequalities.jump^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.jumps _).le_jump b)

theorem rec_le (h : Good G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_succ_self).trans (h.iterate_apply_le k (ih fun j hj => hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem rec_le_jump (h : Good G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b) (h₀ : x 0 ≤ G^[99] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) : G^[99] (x n) ≤ EffectiveHeightInequalities.jump G b := by
  refine (h.iterate_apply_le 99 (h.rec_le 99 h₀ hx)).trans (h.iterate_le_jump ?_)
  have h₁ : n + 2 ≤ G^[98] b := h.add_le hn (h.up (le_trans (by norm_num) (h.thousand_le b)) (by norm_num))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.mul_le (h.up (le_trans (by norm_num) (h.thousand_le b)) (by norm_num)) h₁
  omega

theorem lift_level (h : Good G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) : Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b => by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem level_le (h : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.iterate_le (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end Good

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b := (h.1.up hx hi).trans (h.2 b)

theorem Jump.lift {i : ℕ} (h : Jump (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.level_le_jump (i := 1) (by norm_num) b).trans
    ((h.1.jumps_le 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

theorem boundLaws : BoundLaws := fun _ h =>
  ⟨h.lt, fun i => h.iterate i.succ_pos, h.jump, fun _ _ _ _ => h.iterate_le, fun _ _ _ _ hx hy =>
    ⟨h.add_le hx hy, h.mul_le hx hy, h.pow_le hx hy, h.two_pow_le hx, h.factorial_le hx, h.apply_le hx⟩, h.billion_le,
    fun _ _ _ => h.rec_le_jump, fun i _ hij => h.lift_level i (h.level_le hij), fun _ hi => h.level_le_jump hi,
    fun i j => ⟨h, h.jumps_le i j⟩, fun _ _ hj => ⟨hj.lift, h.jump, hj.2⟩⟩

end AbcNumberFields.V.EffectiveHeightInequalities
