import Erdos1183.GrowthBounds

/-! A fixed multiplicative increase in the index yields an arbitrarily
large fixed polynomial in its bit length in the exponent. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


theorem rank_sep (hl : 2^n ≤ x) (hr : y ≤ 2^(n+1)) (hxy : x ≤ y)
    (hd : 2^n ≤ (y-x)*c) (ht : a*c ≤ delta n) : rank x + a ≤ rank y := by
  rw [(ends hl (hxy.trans hr)).1,(ends (hl.trans hxy) hr).1,rankAt,rankAt,add_assoc]
  apply Nat.add_le_add_left
  rw [Nat.le_div_iff_mul_le (by positivity),add_mul]
  have he : position n y = position n x+(y-x)*delta n := by
    rw [position,position,show y-2^n = (x-2^n)+(y-x) by omega,add_mul]
  rw [he]
  refine Nat.add_le_add (Nat.div_mul_le_self ..) ?_
  exact (Nat.mul_le_mul_left a hd).trans
    (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ ht)

theorem rank_dilate (c h r : ℕ) :
    ∀ᶠ x in atTop, ∀ y, x ≤ (y-x)*c → rank x + h*(lg x+1)^r ≤ rank y := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (delta_major (h*(4*c)) r)
  filter_upwards [lg_large.eventually (eventually_ge_atTop N),eventually_gt_atTop 0] with x hx hp
  intro y hy
  let n := lg x
  let a := h*(n+1)^r
  have hg (j : ℕ) (hj : n ≤ j) : a*(4*c) ≤ delta j := by
    apply le_trans _ (hN j (hx.trans hj))
    unfold a
    rw [mul_right_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hu : x < y := by
    by_contra! ht
    rw [Nat.sub_eq_zero_of_le ht,zero_mul] at hy
    omega
  have hl : 2^n ≤ x := lg_lo hp
  have ht : x < 2^(n+1) := lg_hi x
  by_cases hb : y ≤ 2^(n+1)
  · exact rank_sep hl hb hu.le (hl.trans (hy.trans (Nat.mul_le_mul_left _ (by omega : c ≤ 4*c))))
      (hg n le_rfl)
  let z := 2^(n+1)
  by_cases hh : 2^n ≤ (z-x)*(4*c)
  · exact (rank_sep hl le_rfl ht.le hh (hg n le_rfl)).trans (rank_mono (le_of_not_ge hb))
  have hc : 0 < c := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hy; omega)
  have hn : z ≤ y := le_of_not_ge hb
  have hv : 2^(n+1) ≤ (y-z)*(4*c) := by
    have h1 : (y-x)*c = (z-x)*c + (y-z)*c := by
      rw [← add_mul,show z-x+(y-z) = y-x by omega]
    rw [pow_succ]
    linarith only [hl,hy,h1,not_le.mp hh]
  have hj : z ≤ min y (2^(n+1+1)) := le_min hn
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hv' : z ≤ (min y (2^(n+1+1))-z)*(4*c) := by
    rcases le_total y (2^(n+1+1)) with h|h
    · rw [min_eq_left h]; exact hv
    rw [min_eq_right h,pow_succ,show 2^(n+1) = z by rfl, mul_two,Nat.add_sub_cancel]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact ((Nat.add_le_add_right (rank_mono ht.le) _).trans
    (rank_sep (n := n+1) le_rfl (min_le_right ..) hj hv' (hg _ (Nat.le_succ _)))).trans
      (rank_mono (min_le_left ..))

end
end Erdos1183.Growth
