import Erdos1183.GrowthKnots

/-! The slope on the logarithmic grid dominates any fixed power of
the grid index and is a vanishing fraction of the interpolated value. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


theorem delta_bounds (n : ℕ) :
    2^quart n ≤ delta n * span (quart n) ∧
    delta n * span (quart n) ≤ 2^quart n + 2*span (quart n) := by
  let k := quart n
  let b := span k
  let X := (n-k^4)*2^k
  have hu : n+1-k^4 = n-k^4+1 := by have h1 : k^4 ≤ n := quart_lo _; omega
  have he : delta n + X/b = 1+(X+2^k)/b := by
    have h := delta_sum n
    rw [next_knot,knot,part,part] at h
    change n+(2^k+X/b)+delta n = n+1+(2^k+(n+1-k^4)*2^k/b) at h
    rw [hu,add_mul,one_mul] at h
    unfold X b at *
    omega
  have hb : 0 < b := span_pos _
  have h1 (a : ℕ) : a/b*b ≤ a ∧ a < a/b*b+b := by
    refine ⟨Nat.div_mul_le_self ..,?_⟩
    have hc := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))
    rwa [Nat.succ_mul] at hc
  have hh := congrArg (fun v => v*b) he
  simp only [add_mul,one_mul] at hh
  have := h1 X
  have := h1 (X+2^k)
  change 2^k ≤ delta n * b ∧ delta n * b ≤ 2^k + 2*b
  omega

theorem delta_pos (n : ℕ) : 0 < delta n := by unfold delta; omega

theorem span_tiny : ∀ᶠ n in atTop, 2*span (quart n) ≤ 2^quart n := by
  filter_upwards [quart_large.eventually (pow_small 8 3)] with n h
  have := (span_size (quart n)).2
  omega

theorem delta_upper : ∀ᶠ n in atTop, delta n * (quart n+1)^3 ≤ 2*2^quart n := by
  filter_upwards [span_tiny] with n hn
  have hh := Nat.mul_le_mul_left (delta n) (span_size (quart n)).1
  exact hh.trans ((delta_bounds n).2.trans (by omega))

theorem delta_major (c d : ℕ) : ∀ᶠ n in atTop, c*(n+1)^d ≤ delta n := by
  filter_upwards [quart_large.eventually (pow_small (4*c) (4*d+3))] with n h
  have hp : (n+1)^d ≤ (quart n+1)^(4*d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (quart_hi n) _
  apply Nat.le_of_mul_le_mul_right _ (span_pos (quart n))
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (span_size _).2).trans ?_
  refine le_trans ?_ (h.trans (delta_bounds n).1)
  rw [pow_add]; exact le_of_eq (by ring)

end
end Erdos1183.Growth
