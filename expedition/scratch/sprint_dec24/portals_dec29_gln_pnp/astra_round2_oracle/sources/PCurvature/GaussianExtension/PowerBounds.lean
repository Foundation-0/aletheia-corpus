import PCurvature.DifferentialEquations.Charts

namespace PCurvatureTheory.Gain

structure BoundedByPow (B x : ℝ) (m : ℕ) : Prop where
  two : 2 ≤ B
  nonneg : 0 ≤ x
  le : x ≤ B ^ m

namespace BoundedByPow
variable {B B' x y : ℝ} {m n k l c : ℕ}

theorem one_le (h : BoundedByPow B x m) : 1 ≤ B := one_le_two.trans h.two

theorem of_le (hB : 2 ≤ B) (h₀ : 0 ≤ x) (h : x ≤ B) : BoundedByPow B x 1 := ⟨hB, h₀, by simpa⟩

theorem self (hB : 2 ≤ B) : BoundedByPow B B 1 := of_le hB (by linarith) le_rfl

theorem nat (hB : 2 ≤ B) (C : ℕ) : BoundedByPow B C C :=
  ⟨hB, C.cast_nonneg, le_trans (mod_cast C.lt_two_pow_self.le) (pow_le_pow_left₀ two_pos.le hB C)⟩

theorem anti (h : BoundedByPow B x m) (h₀ : 0 ≤ y) (le : y ≤ x) : BoundedByPow B y m := ⟨h.two, h₀, le.trans h.le⟩

theorem mono (h : BoundedByPow B x m) (le : m ≤ n) : BoundedByPow B x n := ⟨h.two, h.nonneg, h.le.trans (pow_le_pow_right₀ h.one_le le)⟩

theorem base (h : BoundedByPow B x m) (le : B ≤ B') : BoundedByPow B' x m :=
  ⟨h.two.trans le, h.nonneg, h.le.trans (pow_le_pow_left₀ (by linarith [h.two]) le m)⟩

theorem mul (h : BoundedByPow B x m) (h' : BoundedByPow B y n) : BoundedByPow B (x * y) (m + n) :=
  ⟨h.two, mul_nonneg h.nonneg h'.nonneg, pow_add B m n ▸ mul_le_mul h.le h'.le h'.nonneg (h.nonneg.trans h.le)⟩

theorem add (h : BoundedByPow B x m) (h' : BoundedByPow B y n) : BoundedByPow B (x + y) (m + n + 1) := by
  refine ⟨h.two, add_nonneg h.nonneg h'.nonneg, ?_⟩
  rw [pow_succ]
  nlinarith [(h.mono (m.le_add_right n)).le, (h'.mono (n.le_add_left m)).le, h.two, h.nonneg]

theorem pow (h : BoundedByPow B x m) (n : ℕ) : BoundedByPow B (x ^ n) (m * n) :=
  ⟨h.two, pow_nonneg h.nonneg n, pow_mul B m n ▸ pow_le_pow_left₀ h.nonneg h.le n⟩

theorem two_pow (hB : 2 ≤ B) (hk : 0 < k) : 2 ≤ B ^ k := hB.trans (le_self_pow₀ (by linarith) hk.ne')

theorem raise (h : BoundedByPow B x m) (hk : 0 < k) (le : l ≤ c * k) : BoundedByPow (B ^ k) (x ^ l) (m * c) :=
  ⟨two_pow h.two hk, pow_nonneg h.nonneg l, pow_mul B k _ ▸ ((h.pow l).mono (by nlinarith [Nat.mul_le_mul_left m le])).le⟩

theorem cast (hB : 2 ≤ B) (hk : 0 < k) (le : l ≤ c * k) : BoundedByPow (B ^ k) l c :=
  ⟨two_pow hB hk, l.cast_nonneg, pow_mul' B c k ▸ ((nat hB l).mono le).le⟩

theorem norm_sum {α E : Type*} [SeminormedAddCommGroup E] {s : Finset α} {f : α → E} (hs : BoundedByPow B s.card c) (h : ∀ a ∈ s, BoundedByPow B ‖f a‖ m) :
    BoundedByPow B ‖∑ a ∈ s, f a‖ (c + 1 * m) :=
  (hs.mul ((self hs.two).pow m)).anti (norm_nonneg _) (by simpa using norm_sum_le_of_le s fun a ha => (h a ha).le)

theorem norm_mul {u v : ℂ} (h : BoundedByPow B ‖u‖ m) (h' : BoundedByPow B ‖v‖ n) : BoundedByPow B ‖u * v‖ (m + n) := by simpa using h.mul h'

end BoundedByPow
end PCurvatureTheory.Gain
