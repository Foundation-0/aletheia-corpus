import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Basic

/-!
# Residue bookkeeping for the lower-bound construction of `S(3) = 5`

Basic definitions and the elementary modular facts used in `gap.md` and `finite.md`
(`results/grekos-typical-order/`).

* `UniqueAt B x` is *uniqueness at `x`* of `lower.md`.
* `four_sum_not_three_in_class`: if `b` is alone in its class modulo `q` inside `B`, the
  number `n` is in the class `b + 3c`, and `n = x + y + z + w` with all four terms in `B`
  and different from `b`, then no three of the four terms are in class `c`.
  Consequently at least two terms lie outside the class `c` (`gap.md`, "Why replacements
  are needed").
-/

namespace GrekosTypicalOrder

/-- Uniqueness at `x` in `B`: `x + a = u + v` with `a, u, v ∈ B` forces `x ∈ {u, v}`. -/
def UniqueAt (B : Set ℕ) (x : ℕ) : Prop :=
  ∀ a ∈ B, ∀ u ∈ B, ∀ v ∈ B, x + a = u + v → x = u ∨ x = v

lemma UniqueAt.mono {B B' : Set ℕ} {x : ℕ} (h : UniqueAt B x) (hB : B' ⊆ B) :
    UniqueAt B' x :=
  fun a ha u hu v hv e => h a (hB ha) u (hB hu) v (hB hv) e

/-- Uniqueness at `x` forbids `x + a = u + v` unless `x` is one of `u, v`
(contrapositive form). -/
lemma UniqueAt.ne_of_sum {B : Set ℕ} {x : ℕ} (h : UniqueAt B x) {a u v : ℕ}
    (ha : a ∈ B) (hu : u ∈ B) (hv : v ∈ B) (hxu : x ≠ u) (hxv : x ≠ v) :
    x + a ≠ u + v := fun e => (h a ha u hu v hv e).elim hxu hxv

/-- Three terms in class `c` force the fourth into class `b`. -/
lemma fourth_in_class {q b c n x y z w : ℕ} (hn : n ≡ b + 3 * c [MOD q])
    (hs : x + y + z + w = n) (hx : x ≡ c [MOD q]) (hy : y ≡ c [MOD q])
    (hz : z ≡ c [MOD q]) : w ≡ b [MOD q] := by
  have h1 : x + y + z + w ≡ c + c + c + w [MOD q] :=
    (((hx.add hy).add hz).add_right w)
  have h2 : 3 * c + w ≡ 3 * c + b [MOD q] := by
    have : c + c + c + w ≡ b + 3 * c [MOD q] := h1.symm.trans (hs ▸ hn)
    have e1 : c + c + c + w = 3 * c + w := by omega
    have e2 : b + 3 * c = 3 * c + b := by omega
    rwa [e1, e2] at this
  exact Nat.ModEq.add_left_cancel' _ h2

/-- If `b` is alone in its class modulo `q` in `B`, `n ≡ b + 3c`, and `n` is a sum of four
elements of `B \ {b}`, then no three of the four lie in the class of `c`. -/
theorem four_sum_not_three_in_class {B : Set ℕ} {q b c n x y z w : ℕ}
    (halone : ∀ e ∈ B, e ≡ b [MOD q] → e = b) (hn : n ≡ b + 3 * c [MOD q])
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hw : w ∈ B)
    (hxb : x ≠ b) (hyb : y ≠ b) (hzb : z ≠ b) (hwb : w ≠ b)
    (hs : x + y + z + w = n) :
    ¬ (x ≡ c [MOD q] ∧ y ≡ c [MOD q] ∧ z ≡ c [MOD q]) ∧
    ¬ (x ≡ c [MOD q] ∧ y ≡ c [MOD q] ∧ w ≡ c [MOD q]) ∧
    ¬ (x ≡ c [MOD q] ∧ z ≡ c [MOD q] ∧ w ≡ c [MOD q]) ∧
    ¬ (y ≡ c [MOD q] ∧ z ≡ c [MOD q] ∧ w ≡ c [MOD q]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    exact hwb (halone w hw (fourth_in_class hn hs h1 h2 h3))
  · rintro ⟨h1, h2, h3⟩
    exact hzb (halone z hz (fourth_in_class hn (by omega : x + y + w + z = n) h1 h2 h3))
  · rintro ⟨h1, h2, h3⟩
    exact hyb (halone y hy (fourth_in_class hn (by omega : x + z + w + y = n) h1 h2 h3))
  · rintro ⟨h1, h2, h3⟩
    exact hxb (halone x hx (fourth_in_class hn (by omega : y + z + w + x = n) h1 h2 h3))

end GrekosTypicalOrder
