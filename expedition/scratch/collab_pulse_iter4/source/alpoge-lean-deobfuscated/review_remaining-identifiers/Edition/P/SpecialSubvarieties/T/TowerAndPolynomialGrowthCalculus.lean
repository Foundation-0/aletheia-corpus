/- Reading edition
Develops tower estimates for finite type cardinalities and proves closure rules for
polynomial growth bounds on real and natural number functions.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.MixedShimura.P.PolynomialBoundsAndIntegralProjectors
set_option autoImplicit false
noncomputable section
namespace GrowthBounds
variable {i j k R a : ℕ} {α β : Type}
theorem le_tower_of_le_base (hR : ScaleAtLeast65536 R) (h : Le 99 (E 0 R) a) : a ≤ slotDegree 99 R := h hR
namespace Le
theorem parameterCoord (h : a ≤ R) : Le j (E k R) a := pairSub (le_E_of_le k h)
theorem of_le_E_mono (h : a ≤ E i R) (hik : i ≤ k) : Le j (E k R) a := pairSub (up h hik)
theorem card_fin2 {x : Fintype (Fin a)} (h : Le j R a) : Le j R (@Fintype.card (Fin a) x) := h.of_le2 (by convert (Fintype.card_fin a).le)
theorem card_sum2 [Fintype α] [Fintype β] {x : Fintype (α ⊕ β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α ⊕ β) x) := (h.add h').of_le2 (by convert Fintype.card_sum.le)
theorem card_prod2 [Fintype α] [Fintype β] {x : Fintype (α × β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α × β) x) := (h.mul h').of_le2 (by convert (Fintype.card_prod α β).le)
theorem card_option2 [Fintype α] {x : Fintype (Option α)} (h : Le j R (Fintype.card α)) :
    Le (j + 1) R (@Fintype.card (Option α) x) := (h.add (b := 1) discriminant_estimates_le_bound).of_le2 (by convert Fintype.card_option.le)
theorem card_subtype2 [Fintype α] {p : α → Prop} {x : Fintype {y // p y}} (h : Le j R (Fintype.card α)) :
    Le j R (@Fintype.card {y // p y} x) := h.of_le2 (Fintype.card_subtype_le p)
theorem card_fun3 [Fintype α] [Fintype β] {x : Fintype (α → β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 2) R (@Fintype.card (α → β) x) := (h'.pow h).of_le2 (by classical convert (Fintype.card_fun (α := α) (β := β)).le)
end Le
theorem hBoundA {b b' c y B : ℕ} {x A : ℝ} (hb : ScaleAtLeast65536 b') (h1 : b ≤ b') (h2 : c ≤ b') (hANonneg12 : 0 ≤ A) (hx : x ≤ A ^ c)
    (hy : (y : ℝ) ≤ A ^ c) (hB : B ≤ E j (b + ⌈x⌉₊)) : B + y ≤ E (j + 2) (b' + ⌈A⌉₊) := by
  have p : A ^ c ≤ (⌈A⌉₊ ^ c : ℕ) := by push_cast; exact pow_le_pow_left₀ hANonneg12 (Nat.le_ceil A) c
  have hR : ScaleAtLeast65536 (b' + ⌈A⌉₊) := hb.mono (Nat.le_add_right _ _)
  have q : b + ⌈A⌉₊ ^ c ≤ E 1 (b' + ⌈A⌉₊) := le_E_one_of_Le hR ((Le.pairSub (h1.trans (Nat.le_add_right _ _))).add
    ((Le.pairSub (Nat.le_add_left _ _)).pow (Le.pairSub (h2.trans (Nat.le_add_right _ _)))))
  refine le_E_succ_of_Le hR ((Le.pairSub ?_).add (Le.pairSub (up ((Nat.cast_le.1 (hy.trans p)).trans ((Nat.le_add_left _ _).trans q)) (by omega))))
  rw [← E_comp]
  exact hB.trans (E_mono j ((Nat.add_le_add_left (Nat.ceil_le.2 (hx.trans p)) b).trans q))
end GrowthBounds

namespace MixedShimura2
def IsPowerBounded (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace IsPowerBounded
variable {f f' : ℝ → ℝ} {c c' : ℕ}
theorem outputMatrix (h : IsPowerBounded c f) (b : c ≤ c') : ∃ c ≤ c', ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c := ⟨c, b, h⟩
theorem const (a : ℕ) : IsPowerBounded a fun _ => a := fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩
theorem one2 : IsPowerBounded 1 fun _ => 1 := by simpa using const 1
theorem eq_zero_of_zsmul_eq_zero : IsPowerBounded 2 fun _ => 2 := by simpa using const 2
theorem id2 : IsPowerBounded 1 fun A => A := fun A h => ⟨by linarith, by simp⟩
theorem mul (h : IsPowerBounded c f) (h' : IsPowerBounded c' f') : IsPowerBounded (c + c') fun A => f A * f' A := fun A hA =>
  ⟨mul_nonneg (h A hA).1 (h' A hA).1, by rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩
theorem add (h : IsPowerBounded c f) (h' : IsPowerBounded c' f') : IsPowerBounded (c + c' + 1) fun A => f A + f' A := fun A hA => by
  refine ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : IsPowerBounded c f) (n : ℕ) : IsPowerBounded (c * n) fun A => f A ^ n := fun A hA =>
  ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩
end IsPowerBounded
def NatPowerBound (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ c
namespace NatPowerBound
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem outputMatrix (x : NatPowerBound a f) (y : a ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c := ⟨a, y, x⟩
theorem const (k : ℕ) : NatPowerBound k fun _ => k := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)
theorem id2 : NatPowerBound 1 fun W => W := fun _ _ => by simp
theorem mul (x : NatPowerBound a f) (y : NatPowerBound b h) : NatPowerBound (a + b) fun W => f W * h W := fun W w =>
  pow_add W a b ▸ Nat.mul_le_mul (x W w) (y W w)
theorem add (x : NatPowerBound a f) (y : NatPowerBound b h) : NatPowerBound (a + b + 1) fun W => f W + h W := fun W w => by
  have h1 := (x W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (W ^ (a + b)) w
  rw [pow_succ]
  show f W + h W ≤ _
  omega
theorem pow (x : NatPowerBound a f) (k : ℕ) : NatPowerBound (a * k) fun W => f W ^ k := fun W w => pow_mul W a k ▸ Nat.pow_le_pow_left (x W w) k
end NatPowerBound
def ShiftedNatPowerBound (e : ℕ) (f : ℕ → ℕ) : Prop := ∀ N, f N ≤ (N + 2) ^ e
namespace ShiftedNatPowerBound
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem outputMatrix (x : ShiftedNatPowerBound a f) (y : a ≤ b) : ∃ c ≤ b, ∀ N, f N ≤ (N + 2) ^ c := ⟨a, y, x⟩
theorem mono (x : ShiftedNatPowerBound a f) (y : a ≤ b) : ShiftedNatPowerBound b f := fun N => (x N).trans (Nat.pow_le_pow_right (by omega) y)
theorem const (c : ℕ) : ShiftedNatPowerBound c fun _ => c := fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
theorem id2 : ShiftedNatPowerBound 1 fun N => N := fun N => by simp
theorem mul (x : ShiftedNatPowerBound a f) (y : ShiftedNatPowerBound b h) : ShiftedNatPowerBound (a + b) fun N => f N * h N := fun N =>
  pow_add (N + 2) a b ▸ Nat.mul_le_mul (x N) (y N)
theorem add (x : ShiftedNatPowerBound a f) (y : ShiftedNatPowerBound b h) : ShiftedNatPowerBound (a + b + 1) fun N => f N + h N := fun N => by
  have h1 := (x N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]
  show f N + h N ≤ _
  nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]
theorem pow (x : ShiftedNatPowerBound a f) (k : ℕ) : ShiftedNatPowerBound (a * k) fun N => f N ^ k := fun N =>
  pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (x N) k
theorem comp (x : ShiftedNatPowerBound a f) (y : ShiftedNatPowerBound b h) : ShiftedNatPowerBound ((b + 2 + 1) * a) fun N => f (h N) := fun N =>
  (x _).trans ((y.add (const 2)).pow a N)
theorem rowSchedule (κ : Type) [Fintype κ] : ShiftedNatPowerBound ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ) (ParabolicLieAlgebraBounds.rowSchedule κ) :=
  (const _).mul ((id2.add (const 1)).pow _)
theorem quadratic_schedule_bound (κ : Type) [Fintype κ] : ShiftedNatPowerBound ((Fintype.card κ + (1 + 1) + 2 + 1) *
    ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ)) (ParabolicLieAlgebraBounds.quadratic_schedule_bound κ) := (rowSchedule κ).comp ((const _).mul (id2.mul id2))
end ShiftedNatPowerBound
end MixedShimura2
