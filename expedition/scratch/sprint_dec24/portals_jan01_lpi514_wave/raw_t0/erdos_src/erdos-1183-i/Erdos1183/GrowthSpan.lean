import Erdos1183.GrowthBounds

/-! Near-phase epochs extend through a factor polynomial in rank.
On this entire range the rank itself increases by an arbitrarily
small relative factor. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


theorem next_quart (c : ℕ) : ∀ᶠ n in atTop, ∀ m,
    m ≤ n+c*(quart n+1) → quart m ≤ quart n + 1 := by
  filter_upwards [quart_large.eventually (eventually_ge_atTop c)] with n hn
  intro m hm
  have h1 : c*(quart n+1) ≤ (quart n+1+1)^3 := by
    refine (Nat.mul_le_mul (show c ≤ quart n+1+1 by omega)
      (show quart n+1 ≤ quart n+1+1 by omega)).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have h2 := h1.trans (span_size (quart n+1)).1
  apply Nat.le_of_lt_succ
  rw [quart_lt, Nat.succ_eq_add_one]
  have := span_add (quart n+1)
  have := quart_hi n
  omega

theorem total_delta (hn : ∀ j ≥ n, delta j * (quart j+1)^3 ≤ 2*2^quart j)
    (hm : n ≤ m) (ht : quart m ≤ quart n+1) :
    (m+knot m)*(quart n+1)^3 ≤
      (n+knot n)*(quart n+1)^3+(m-n)*(4*2^quart n) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : quart m ≤ quart n+1 := (quart_mono (Nat.le_succ m)).trans ht
    have h2 : delta m*(quart n+1)^3 ≤ 4*2^quart n := by
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (quart_mono hm)) _)).trans
        ((hn _ hm).trans ?_)
      have hh := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) h1)
      rw [pow_succ'] at hh
      exact hh.trans_eq (by ring)
    rw [← delta_sum,add_mul,
      show m+1-n = m-n+1 by omega,add_mul (m-n),one_mul,← add_assoc]
    exact Nat.add_le_add (ih h1) h2

theorem rank_span (c h : ℕ) : ∀ᶠ x in atTop, ∀ y,
    x ≤ y → lg y+1 ≤ lg x+c*(order x+1) →
    h*rank y ≤ (h+1)*rank x := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 delta_upper
  filter_upwards [lg_large.eventually (next_quart c),
    lg_large.eventually (eventually_ge_atTop b),
    order_large.eventually (eventually_ge_atTop (4*h*c))] with x hn hx hk
  intro y he hh
  have h1 := total_delta (fun j hj => hb j (hx.trans hj))
    ((lg_mono he).trans (Nat.le_succ _)) (hn _ hh)
  let d := order x+1
  have h2 : h*((lg y+1-lg x)*(4*2^order x)) ≤ rank x*d^3 := by
    have hh' : lg y+1-lg x ≤ c*d := by unfold d; omega
    have hu : 4*h*c ≤ d^2 := (show 4*h*c ≤ d by unfold d; omega).trans
      (Nat.le_self_pow (by decide) _)
    calc
      _ ≤ h*((c*d)*(4*2^order x)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh')
      _ = 2^order x*((4*h*c)*d) := by ring
      _ ≤ rank x*(d^2*d) := Nat.mul_le_mul (rank_lower x) (Nat.mul_le_mul_right _ hu)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^3 by unfold d; positivity)
  have h3 := Nat.mul_le_mul_right (d^3) (rank_pair y).2
  have h4 := Nat.mul_le_mul_right (d^3) (rank_pair x).1
  have h5 : rank y*d^3 ≤ rank x*d^3+(lg y+1-lg x)*(4*2^order x) :=
    h3.trans (h1.trans (Nat.add_le_add_right h4 _))
  linarith only [h2,Nat.mul_le_mul_left h h5]

end
end Erdos1183.Growth
