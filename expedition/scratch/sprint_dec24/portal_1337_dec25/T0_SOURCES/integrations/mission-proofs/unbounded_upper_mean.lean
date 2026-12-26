-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeConvexTilingSideAverages.Proof_unbounded_upper_mean.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeConvexTilingSideAverages

open Prove2MeConvexTilingSideAverages

open scoped BigOperators

namespace Prove2MeConvexTilingSideAverages.Proof_unbounded_upper_mean

lemma mem_ball' (p q : Plane) (r : ℝ) (hr : 0 ≤ r) :
    p ∈ Metric.closedBall q r ↔ (p 0 - q 0)^2 + (p 1 - q 1)^2 ≤ r^2 := by
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_le_left hr]
  simp [Real.dist_eq, sq_abs]

lemma sep (A B : Set Plane) (a b c : ℝ) (hab : 0 < a^2+b^2)
    (hA : ∀ p ∈ A, a * p 0 + b * p 1 ≤ c) (hB : ∀ p ∈ B, c ≤ a * p 0 + b * p 1) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro p pA pB
  have hc : Continuous (fun t : ℝ => p + t • (!₂[a,b] : Plane)) := by fun_prop
  have h0 : ∀ᶠ t in nhds (0:ℝ), p + t • (!₂[a,b] : Plane) ∈ interior A :=
    hc.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by simpa using pA))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h0
  have h1 := hA _ (interior_subset (h (y := ε/2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)))
  have h2 := hB p (interior_subset pB)
  simp at h1
  nlinarith [mul_pos hε hab]

def Tz (x0 x1 a c b d : ℝ) : Set Plane :=
  {p | x0 ≤ p 0 ∧ p 0 ≤ x1 ∧ a * p 0 + c ≤ p 1 ∧ p 1 ≤ b * p 0 + d}

lemma mul_bd (a x r : ℝ) (ha : |a| ≤ 1) (hx : |x| ≤ r) : |a * x| ≤ r := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg x]

lemma Tz_ecc (x0 x1 a c b d : ℝ) (hw : 8 ≤ x1 - x0) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h1 : ∀ x, x0 ≤ x → x ≤ x1 → a*x+c+(x1-x0)/2 ≤ b*x+d)
    (h2 : ∀ x, x0 ≤ x → x ≤ x1 → b*x+d ≤ a*x+c+3*(x1-x0)) :
    ∃ (a' b' : Plane) (r : ℝ), 1 ≤ r ∧ Metric.closedBall a' r ⊆ Tz x0 x1 a c b d ∧
      Tz x0 x1 a c b d ⊆ Metric.closedBall b' (20 * r) := by
  have e1 := h1 ((x0+x1)/2) (by linarith) (by linarith)
  have e2 := h2 ((x0+x1)/2) (by linarith) (by linarith)
  refine ⟨!₂[(x0+x1)/2, ((a+b)*((x0+x1)/2)+c+d)/2], !₂[(x0+x1)/2, ((a+b)*((x0+x1)/2)+c+d)/2],
    (x1-x0)/8, by linarith, ?_, ?_⟩
  · intro p hp
    rw [mem_ball' _ _ _ (by linarith)] at hp
    simp at hp
    have k1 : |p 0 - (x0+x1)/2| ≤ (x1-x0)/8 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1 - ((a+b)*((x0+x1)/2)+c+d)/2)]) (by linarith)
    have k2 : |p 1 - ((a+b)*((x0+x1)/2)+c+d)/2| ≤ (x1-x0)/8 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 0 - (x0+x1)/2)]) (by linarith)
    have k3 := abs_le.1 (mul_bd a _ _ ha k1)
    have k4 := abs_le.1 (mul_bd b _ _ hb k1)
    rw [abs_le] at k1 k2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro p hp
    obtain ⟨q1, q2, q3, q4⟩ := hp
    rw [mem_ball' _ _ _ (by linarith)]
    simp
    have k1 : |p 0 - (x0+x1)/2| ≤ (x1-x0)/2 := by rw [abs_le]; constructor <;> linarith
    have k3 := abs_le.1 (mul_bd a _ _ ha k1)
    have k4 := abs_le.1 (mul_bd b _ _ hb k1)
    have k2 : |p 1 - ((a+b)*((x0+x1)/2)+c+d)/2| ≤ 2*(x1-x0) := by
      rw [abs_le]; constructor <;> linarith
    have s1 := sq_le_sq' (abs_le.1 k1).1 (abs_le.1 k1).2
    have s2 := sq_le_sq' (abs_le.1 k2).1 (abs_le.1 k2).2
    nlinarith

lemma Tz_convex (x0 x1 a c b d : ℝ) : Convex ℝ (Tz x0 x1 a c b d) := by
  intro p hp q hq s t hs ht hst
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, q4⟩ := hq
  have hs' : s = 1 - t := by linarith
  subst hs'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> nlinarith

lemma Tz_closed (x0 x1 a c b d : ℝ) : IsClosed (Tz x0 x1 a c b d) := by
  have h0 : Continuous (fun p : Plane => p 0) := by fun_prop
  have h1 : Continuous (fun p : Plane => p 1) := by fun_prop
  exact (isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter
    ((isClosed_le ((continuous_const.mul h0).add continuous_const) h1).inter
      (isClosed_le h1 ((continuous_const.mul h0).add continuous_const))))

lemma Tz_compact (x0 x1 a c b d : ℝ) (b' : Plane) (r : ℝ)
    (h : Tz x0 x1 a c b d ⊆ Metric.closedBall b' r) : IsCompact (Tz x0 x1 a c b d) :=
  (isCompact_closedBall b' r).of_isClosed_subset (Tz_closed _ _ _ _ _ _) h

noncomputable def ht (L x : ℝ) : ℝ := √(4*L^2 - x^2)

lemma ht_sq (L x : ℝ) (h1 : -L ≤ x) (h2 : x ≤ L) : ht L x ^ 2 = 4*L^2 - x^2 :=
  Real.sq_sqrt (by nlinarith)

lemma ht_nonneg (L x : ℝ) : 0 ≤ ht L x := Real.sqrt_nonneg _

lemma ht_lo (L x : ℝ) (h1 : -L ≤ x) (h2 : x ≤ L) : 1.7 * L ≤ ht L x :=
  Real.le_sqrt_of_sq_le (by nlinarith)

lemma ht_hi (L x : ℝ) (h1 : -L ≤ x) (h2 : x ≤ L) : ht L x ≤ 2 * L :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg x]⟩

lemma ht_conc (L x y z : ℝ) (h1 : -L ≤ x) (h2 : x ≤ y) (h3 : y ≤ z) (h4 : z ≤ L) :
    (z-y) * ht L x + (y-x) * ht L z ≤ (z-x) * ht L y := by
  have a1 := ht_sq L x h1 (by linarith)
  have a2 := ht_sq L y (by linarith) (by linarith)
  have a3 := ht_sq L z (by linarith) h4
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ ?_)
  · have e : ((z-x) * ht L y)^2 = (z-x)^2*(4*L^2) - ((z-y)*x+(y-x)*z)^2 := by
      rw [mul_pow, a2]; ring
    rw [e]
    have k : ht L x * ht L z + x*z ≤ 4*L^2 := by
      nlinarith [sq_nonneg (ht L x - ht L z), sq_nonneg (x-z)]
    have k2 := mul_le_mul_of_nonneg_left k (mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2))
    have e2 : ((z-y) * ht L x + (y-x) * ht L z)^2 = (z-y)^2*(4*L^2-x^2) + (y-x)^2*(4*L^2-z^2)
      + 2*((z-y)*(y-x)*(ht L x * ht L z)) := by rw [← a1, ← a3]; ring
    rw [e2]
    nlinarith
  · exact mul_nonneg (by linarith) (ht_nonneg _ _)

lemma grid (n : ℕ) (hn : 0 < n) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ n) :
    ∃ i : ℕ, i < n ∧ (i:ℝ) ≤ t ∧ t ≤ i + 1 := by
  rcases h1.lt_or_eq with h | h
  · exact ⟨⌊t⌋₊, (Nat.floor_lt h0).2 h, Nat.floor_le h0, (Nat.lt_floor_add_one t).le⟩
  · refine ⟨n-1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub (by omega)] <;> push_cast <;> linarith

lemma seq_exists : ∃ n : ℕ → ℕ, (∀ k, 0 < n k ∧ n k ≤ 3^k) ∧ ∀ M K : ℕ, ∃ k, K ≤ k ∧
    M * (2 + ∑ j ∈ Finset.range k, (4 + n j * n j)) < n k := by
  classical
  refine ⟨fun k => if ∃ m, k = 4^m then 3^k else 1, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨one_pos, Nat.one_le_pow _ _ (by norm_num)⟩
  · intro M K
    set m := 22*M+K+1 with hm
    set t := 4^m with ht
    have hmt : m < t := Nat.lt_pow_self (by norm_num)
    refine ⟨4^(m+1), by rw [pow_succ]; omega, ?_⟩
    dsimp only
    rw [if_pos ⟨_, rfl⟩]
    have hb : ∀ j ∈ Finset.range (4^(m+1)),
        (4 + (if ∃ m, j = 4^m then 3^j else 1) * (if ∃ m, j = 4^m then 3^j else 1)) ≤ 4 + 9^t := by
      intro j hj
      rw [Finset.mem_range] at hj
      split_ifs with h
      · obtain ⟨a, rfl⟩ := h
        have h1 : a < m+1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hj
        have h2 : 4^a ≤ t := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [← mul_pow]
        have := Nat.pow_le_pow_right (n := 9) (by norm_num) h2
        norm_num at this ⊢
        exact this
      · have : 1 ≤ 9^t := Nat.one_le_pow _ _ (by norm_num)
        omega
    have hs := Finset.sum_le_sum hb
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs
    have e1 : 4^(m+1) = 4*t := by rw [pow_succ]; ring
    have e2 : 3^(4^(m+1)) = 9^t * 9^t := by
      rw [e1, ← mul_pow, pow_mul]; norm_num
    rw [e2]
    rw [e1] at hs ⊢
    have h9 : 1 ≤ 9^t := Nat.one_le_pow _ _ (by norm_num)
    have h4 : t*t ≤ 9^t := by
      have : t < 3^t := Nat.lt_pow_self (by norm_num)
      calc t*t ≤ 3^t*3^t := Nat.mul_le_mul this.le this.le
        _ = 9^t := by rw [← mul_pow]; norm_num
    have h5 : 22*M*t < t*t := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    calc _ ≤ M * (2 + 4*t*(4+9^t)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hs _)
      _ ≤ M * (22*t*9^t) := by
        apply Nat.mul_le_mul_left
        have : 1 ≤ t := by omega
        nlinarith [Nat.mul_le_mul this h9]
      _ = (22*M*t) * 9^t := by ring
      _ < 9^t*9^t := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

noncomputable def nx (L : ℝ) (n i : ℕ) : ℝ := -L + 2*L/n*i
noncomputable def sl (L : ℝ) (n i : ℕ) : ℝ := (ht L (nx L n (i+1)) - ht L (nx L n i)) / (2*L/n)
noncomputable def ic (L : ℝ) (n i : ℕ) : ℝ := ht L (nx L n i) - sl L n i * nx L n i

lemma nx_zero (L : ℝ) (n : ℕ) : nx L n 0 = -L := by simp [nx]
lemma nx_last (L : ℝ) (n : ℕ) (hn : 0 < n) : nx L n n = L := by
  have : (n:ℝ) ≠ 0 := by positivity
  unfold nx; field_simp; ring
lemma nx_succ (L : ℝ) (n i : ℕ) : nx L n (i+1) = nx L n i + 2*L/n := by
  unfold nx; push_cast; ring
lemma nx_mono (L : ℝ) (hL : 0 < L) (n i j : ℕ) (h : i ≤ j) : nx L n i ≤ nx L n j := by
  unfold nx
  have : (i:ℝ) ≤ j := by exact_mod_cast h
  have h2 : 0 ≤ 2*L/n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h2]
lemma nx_lo (L : ℝ) (hL : 0 < L) (n i : ℕ) : -L ≤ nx L n i := by
  rw [← nx_zero L n]; exact nx_mono L hL n 0 i (by omega)
lemma nx_hi (L : ℝ) (hL : 0 < L) (n i : ℕ) (h : i ≤ n) (hn : 0 < n) : nx L n i ≤ L := by
  conv_rhs => rw [← nx_last L n hn]
  exact nx_mono L hL n i n h

lemma sl_mul (L : ℝ) (hL : 0 < L) (n i : ℕ) (hn : 0 < n) :
    sl L n i * (2*L/n) = ht L (nx L n (i+1)) - ht L (nx L n i) := by
  unfold sl
  have : 2*L/n ≠ 0 := by positivity
  field_simp

lemma ch_left (L : ℝ) (n i : ℕ) : sl L n i * nx L n i + ic L n i = ht L (nx L n i) := by
  unfold ic; ring
lemma ch_right (L : ℝ) (hL : 0 < L) (n i : ℕ) (hn : 0 < n) :
    sl L n i * nx L n (i+1) + ic L n i = ht L (nx L n (i+1)) := by
  have := sl_mul L hL n i hn
  have h2 := nx_succ L n i
  rw [h2] at this ⊢
  unfold ic; linarith

lemma sl_abs (L : ℝ) (hL : 0 < L) (n i : ℕ) (h : i < n) : |sl L n i| ≤ 1 := by
  have hn : 0 < n := by omega
  have hw : 0 < 2*L/n := by positivity
  have h1 := nx_lo L hL n i
  have h2 := nx_hi L hL n (i+1) h hn
  have h3 := nx_succ L n i
  have a1 := ht_sq L _ h1 (by linarith)
  have a2 := ht_sq L _ (by linarith) h2
  have b1 := ht_lo L _ h1 (by linarith)
  have b2 := ht_lo L _ (by linarith) h2
  unfold sl
  rw [abs_div, abs_of_pos hw, div_le_one hw, abs_le]
  have hww : 2*L/n = nx L n (i+1) - nx L n i := by linarith
  rw [hww] at hw ⊢
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos hw hL, mul_nonneg hw.le (by linarith : 0 ≤ 2*L - (nx L n (i+1) + nx L n i))]
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos hw hL, mul_nonneg hw.le (by linarith : 0 ≤ 2*L + (nx L n (i+1) + nx L n i))]

lemma lin_lo (a c u v x m : ℝ) (h1 : u ≤ x) (h2 : x ≤ v) (hu : m ≤ a*u+c) (hv : m ≤ a*v+c) :
    m ≤ a*x+c := by
  rcases le_total 0 a with h | h <;> nlinarith
lemma lin_hi (a c u v x m : ℝ) (h1 : u ≤ x) (h2 : x ≤ v) (hu : a*u+c ≤ m) (hv : a*v+c ≤ m) :
    a*x+c ≤ m := by
  rcases le_total 0 a with h | h <;> nlinarith

lemma ch_lo (L : ℝ) (hL : 0 < L) (n i : ℕ) (h : i < n) (x : ℝ) (h1 : nx L n i ≤ x)
    (h2 : x ≤ nx L n (i+1)) : 1.7 * L ≤ sl L n i * x + ic L n i := by
  have hn : 0 < n := by omega
  apply lin_lo _ _ _ _ _ _ h1 h2
  · rw [ch_left]; exact ht_lo _ _ (nx_lo L hL n i) (nx_hi L hL n i h.le hn)
  · rw [ch_right L hL n i hn]; exact ht_lo _ _ (nx_lo L hL n _) (nx_hi L hL n _ h hn)
lemma ch_hi (L : ℝ) (hL : 0 < L) (n i : ℕ) (h : i < n) (x : ℝ) (h1 : nx L n i ≤ x)
    (h2 : x ≤ nx L n (i+1)) : sl L n i * x + ic L n i ≤ 2 * L := by
  have hn : 0 < n := by omega
  apply lin_hi _ _ _ _ _ _ h1 h2
  · rw [ch_left]; exact ht_hi _ _ (nx_lo L hL n i) (nx_hi L hL n i h.le hn)
  · rw [ch_right L hL n i hn]; exact ht_hi _ _ (nx_lo L hL n _) (nx_hi L hL n _ h hn)

lemma ch_above (L : ℝ) (hL : 0 < L) (n i j : ℕ) (h : i < n) (hj : j ≤ n) :
    ht L (nx L n j) ≤ sl L n i * nx L n j + ic L n i := by
  have hn : 0 < n := by omega
  have hw : 0 < 2*L/n := by positivity
  have hs := sl_mul L hL n i hn
  have h3 := nx_succ L n i
  have hww : 2*L/n = nx L n (i+1) - nx L n i := by linarith
  unfold ic
  rw [hww] at hw hs
  refine le_of_mul_le_mul_left ?_ hw
  have e : (nx L n (i+1) - nx L n i) * (sl L n i * nx L n j + (ht L (nx L n i) - sl L n i * nx L n i))
    = (ht L (nx L n (i+1)) - ht L (nx L n i)) * (nx L n j - nx L n i)
      + (nx L n (i+1) - nx L n i) * ht L (nx L n i) := by rw [← hs]; ring
  rw [e]
  rcases Nat.lt_or_ge i j with hij | hij
  · have := ht_conc L (nx L n i) (nx L n (i+1)) (nx L n j) (nx_lo L hL n i) (by linarith)
      (nx_mono L hL n _ _ hij) (nx_hi L hL n j hj hn)
    linarith
  · have := ht_conc L (nx L n j) (nx L n i) (nx L n (i+1)) (nx_lo L hL n j)
      (nx_mono L hL n _ _ hij) (by linarith) (nx_hi L hL n _ h hn)
    linarith

noncomputable def nd (L : ℝ) (n i : ℕ) : Plane := !₂[nx L n i, ht L (nx L n i)]

noncomputable def Pg (L : ℝ) (n : ℕ) : Set Plane :=
  {!₂[-L, L], !₂[L, L]} ∪ (nd L n '' (Finset.range (n+1) : Set ℕ))

noncomputable def Pp (L : ℝ) (n : ℕ) : Set Plane := convexHull ℝ (Pg L n)

lemma Pg_fin (L : ℝ) (n : ℕ) : (Pg L n).Finite :=
  (Set.toFinite _).union ((Finset.finite_toSet _).image _)

lemma Pp_min (L : ℝ) (n : ℕ) (C : Set Plane) (hC : Convex ℝ C) (h1 : !₂[-L, L] ∈ C)
    (h2 : !₂[L, L] ∈ C) (h3 : ∀ i ≤ n, nd L n i ∈ C) : Pp L n ⊆ C := by
  apply convexHull_min _ hC
  rintro p (hp | ⟨i, hi, rfl⟩)
  · rcases hp with rfl | rfl <;> assumption
  · simp at hi; exact h3 i (by omega)

lemma Pp_half (L : ℝ) (hL : 0 < L) (n i : ℕ) (h : i < n) :
    Pp L n ⊆ Tz (-L) L 0 L (sl L n i) (ic L n i) := by
  have hn : 0 < n := by omega
  have a0 := ch_above L hL n i 0 h (by omega)
  have a1 := ch_above L hL n i n h le_rfl
  rw [nx_zero] at a0
  rw [nx_last L n hn] at a1
  have b0 := ht_lo L (-L) (by linarith) (by linarith)
  have b1 := ht_lo L L (by linarith) (by linarith)
  apply Pp_min _ _ _ (Tz_convex _ _ _ _ _ _)
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · intro j hj
    have c0 := ch_above L hL n i j h hj
    have c1 := nx_lo L hL n j
    have c2 := nx_hi L hL n j hj hn
    have c3 := ht_lo L _ c1 c2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [nd] <;> linarith

lemma Pp_ball (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) :
    Pp L n ⊆ Metric.closedBall 0 (2*L) := by
  apply Pp_min _ _ _ (convex_closedBall _ _)
  · rw [mem_ball' _ _ _ (by linarith)]; simp; nlinarith
  · rw [mem_ball' _ _ _ (by linarith)]; simp; nlinarith
  · intro j hj
    have := ht_sq L _ (nx_lo L hL n j) (nx_hi L hL n j hj hn)
    rw [mem_ball' _ _ _ (by linarith)]; simp [nd]; nlinarith

lemma Pp_top (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) (p : Plane) (hp : p ∈ Pp L n) :
    -L ≤ p 0 ∧ p 0 ≤ L ∧ L ≤ p 1 ∧ p 1 ≤ 2*L := by
  obtain ⟨h1, h2, h3, _⟩ := Pp_half L hL n 0 hn hp
  have := Pp_ball L hL n hn hp
  rw [mem_ball' _ _ _ (by linarith)] at this
  simp at this
  exact ⟨h1, h2, by linarith, by nlinarith [sq_nonneg (p 0)]⟩

lemma conv_line (C : Set Plane) (hC : Convex ℝ C) (u v x a c : ℝ) (h1 : u ≤ x) (h2 : x ≤ v)
    (huv : u < v) (hu : !₂[u, a*u+c] ∈ C) (hv : !₂[v, a*v+c] ∈ C) : !₂[x, a*x+c] ∈ C := by
  have hd : 0 < v - u := by linarith
  have := hC hu hv (a := (v-x)/(v-u)) (b := (x-u)/(v-u)) (div_nonneg (by linarith) hd.le)
    (div_nonneg (by linarith) hd.le) (by field_simp; ring)
  convert this using 1
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

lemma conv_vert (C : Set Plane) (hC : Convex ℝ C) (u v x y : ℝ) (h1 : u ≤ y) (h2 : y ≤ v)
    (huv : u < v) (hu : !₂[x, u] ∈ C) (hv : !₂[x, v] ∈ C) : !₂[x, y] ∈ C := by
  have hd : 0 < v - u := by linarith
  have := hC hu hv (a := (v-y)/(v-u)) (b := (y-u)/(v-u)) (div_nonneg (by linarith) hd.le)
    (div_nonneg (by linarith) hd.le) (by field_simp; ring)
  convert this using 1
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

lemma Pp_nd (L : ℝ) (n i : ℕ) (h : i ≤ n) : nd L n i ∈ Pp L n :=
  subset_convexHull ℝ _ (Or.inr ⟨i, by simp; omega, rfl⟩)

lemma Pp_mem (L : ℝ) (hL : 0 < L) (n i : ℕ) (h : i < n) (p : Plane) (h1 : nx L n i ≤ p 0)
    (h2 : p 0 ≤ nx L n (i+1)) (h3 : L ≤ p 1) (h4 : p 1 ≤ sl L n i * p 0 + ic L n i) :
    p ∈ Pp L n := by
  have hn : 0 < n := by omega
  have hC : Convex ℝ (Pp L n) := convex_convexHull _ _
  have hw : 0 < 2*L/n := by positivity
  have hs := nx_succ L n i
  have b := conv_line _ hC (-L) L (p 0) 0 L (by linarith [nx_lo L hL n i])
    (by linarith [nx_hi L hL n _ h hn]) (by linarith)
    (subset_convexHull ℝ _ (Or.inl (by simp))) (subset_convexHull ℝ _ (Or.inl (by simp)))
  have t := conv_line _ hC (nx L n i) (nx L n (i+1)) (p 0) (sl L n i) (ic L n i) h1 h2 (by linarith)
    (by rw [ch_left]; exact Pp_nd L n i h.le) (by rw [ch_right L hL n i hn]; exact Pp_nd L n _ h)
  have := conv_vert _ hC _ _ _ (p 1) (by linarith) h4 (by linarith [ch_lo L hL n i h _ h1 h2]) b t
  convert this using 1
  ext i
  fin_cases i <;> simp

lemma grid_x (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) (x : ℝ) (h1 : -L ≤ x) (h2 : x ≤ L) :
    ∃ i < n, nx L n i ≤ x ∧ x ≤ nx L n (i+1) := by
  have hn' : (0:ℝ) < n := by positivity
  obtain ⟨i, hi, a, b⟩ := grid n hn ((x+L)*n/(2*L)) (by apply div_nonneg _ (by linarith); nlinarith)
    (by rw [div_le_iff₀ (by linarith)]; nlinarith)
  rw [le_div_iff₀ (by linarith)] at a
  rw [div_le_iff₀ (by linarith)] at b
  refine ⟨i, hi, ?_, ?_⟩
  · have : 2*L/n*i ≤ x + L := by rw [div_mul_eq_mul_div, div_le_iff₀ hn']; linarith
    unfold nx; linarith
  · have : x + L ≤ 2*L/n*(i+1) := by rw [div_mul_eq_mul_div, le_div_iff₀ hn']; linarith
    unfold nx; push_cast; linarith

lemma Pp_ecc (L : ℝ) (hL : 4 ≤ L) (n : ℕ) (hn : 0 < n) :
    ∃ (a' b' : Plane) (r : ℝ), 1 ≤ r ∧ Metric.closedBall a' r ⊆ Pp L n ∧
      Pp L n ⊆ Metric.closedBall b' (20 * r) := by
  refine ⟨!₂[0, 1.35*L], 0, 0.35*L, by linarith, ?_, (Pp_ball L (by linarith) n hn).trans
    (Metric.closedBall_subset_closedBall (by linarith))⟩
  intro p hp
  rw [mem_ball' _ _ _ (by linarith)] at hp
  simp at hp
  have k1 : |p 0| ≤ 0.35*L := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1 - 1.35*L)]) (by linarith)
  have k2 : |p 1 - 1.35*L| ≤ 0.35*L := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 0)]) (by linarith)
  rw [abs_le] at k1 k2
  obtain ⟨i, hi, a, b⟩ := grid_x L (by linarith) n hn (p 0) (by linarith) (by linarith)
  exact Pp_mem L (by linarith) n i hi p a b (by linarith)
    (by linarith [ch_lo L (by linarith) n i hi _ a b])

lemma Pp_ext (L : ℝ) (hL : 0 < L) (n i : ℕ) (hn : 0 < n) (h : i ≤ n) :
    nd L n i ∈ (Pp L n).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨Pp_nd L n i h, ?_⟩
  intro p hp q hq hpq
  obtain ⟨s, t, hs, ht', hst, e⟩ := hpq
  have hp := Pp_ball L hL n hn hp
  have hq := Pp_ball L hL n hn hq
  rw [mem_ball' _ _ _ (by linarith)] at hp hq
  simp at hp hq
  have hh := ht_sq L _ (nx_lo L hL n i) (nx_hi L hL n i h hn)
  have e0 : s * p 0 + t * q 0 = nx L n i := by
    have := congrArg (fun z : Plane => z 0) e; simpa [nd] using this
  have e1 : s * p 1 + t * q 1 = ht L (nx L n i) := by
    have := congrArg (fun z : Plane => z 1) e; simpa [nd] using this
  have hs' : s = 1 - t := by linarith
  have key : s*t*((p 0 - q 0)^2 + (p 1 - q 1)^2) ≤ 0 := by
    have k1 : (s * p 0 + t * q 0)^2 + (s * p 1 + t * q 1)^2 = 4*L^2 := by rw [e0, e1, hh]; ring
    have k2 := mul_le_mul_of_nonneg_left hp hs.le
    have k3 := mul_le_mul_of_nonneg_left hq ht'.le
    subst hs'
    nlinarith
  have hst0 : 0 < s*t := mul_pos hs ht'
  have k : (p 0 - q 0)^2 + (p 1 - q 1)^2 ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hst0 hc]
  have z0 : p 0 = q 0 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  have z1 : p 1 = q 1 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  have hpq : p = q := by ext i; fin_cases i <;> simpa
  subst hpq
  have : p = nd L n i := by rw [← e, ← add_smul, hst, one_smul]
  exact ⟨this, this⟩

lemma Pp_sides (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) : n ≤ sideCount (Pp L n) := by
  have hsub : nd L n '' (Finset.range (n+1) : Set ℕ) ⊆ (Pp L n).extremePoints ℝ := by
    rintro _ ⟨i, hi, rfl⟩
    simp at hi
    exact Pp_ext L hL n i hn (by omega)
  have hfin : ((Pp L n).extremePoints ℝ).Finite :=
    (Pg_fin L n).subset extremePoints_convexHull_subset
  have h := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_image_of_injective, Set.ncard_coe_finset, Finset.card_range] at h
  · unfold sideCount
    rw [Nat.card_coe_set_eq]; omega
  · intro i j hij
    have := congrArg (fun z : Plane => z 0) hij
    have hw : 2*L/n ≠ 0 := by positivity
    simp [nd, nx] at this
    rcases this with h | h
    · exact h
    · rcases h with h | h
      · exact absurd h hL.ne'
      · omega

noncomputable def ls (L : ℝ) (n i j : ℕ) : ℝ := (1 - (j:ℝ)/n) * sl L n i
noncomputable def lc (L : ℝ) (n i j : ℕ) : ℝ := (1 - (j:ℝ)/n) * ic L n i + (j:ℝ)/n * (3*L)

lemma lo_eq (L : ℝ) (n i j : ℕ) (x : ℝ) : ls L n i j * x + lc L n i j =
    (sl L n i * x + ic L n i) + (j:ℝ)/n * (3*L - (sl L n i * x + ic L n i)) := by
  unfold ls lc; ring

lemma lo_succ (L : ℝ) (n i j : ℕ) (x : ℝ) : ls L n i (j+1) * x + lc L n i (j+1) =
    (ls L n i j * x + lc L n i j) + (1:ℝ)/n * (3*L - (sl L n i * x + ic L n i)) := by
  rw [lo_eq, lo_eq]; push_cast; ring

noncomputable def Tp (L : ℝ) (n i j : ℕ) : Set Plane :=
  Tz (nx L n i) (nx L n (i+1)) (ls L n i j) (lc L n i j) (ls L n i (j+1)) (lc L n i (j+1))

lemma frac_le (n j : ℕ) (h : j ≤ n) (hn : 0 < n) : 0 ≤ (j:ℝ)/n ∧ (j:ℝ)/n ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast h

lemma lo_mono (L : ℝ) (hL : 0 < L) (n i j j' : ℕ) (hi : i < n) (h : j ≤ j') (x : ℝ)
    (h1 : nx L n i ≤ x) (h2 : x ≤ nx L n (i+1)) :
    ls L n i j * x + lc L n i j ≤ ls L n i j' * x + lc L n i j' := by
  rw [lo_eq, lo_eq]
  have a := ch_hi L hL n i hi x h1 h2
  have b : (j:ℝ)/n ≤ (j':ℝ)/n := by gcongr
  have := mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ 3*L - (sl L n i * x + ic L n i))
  linarith

lemma Tp_bd (L : ℝ) (hL : 0 < L) (n i j : ℕ) (hi : i < n) (hj : j < n) (p : Plane)
    (hp : p ∈ Tp L n i j) : -L ≤ p 0 ∧ p 0 ≤ L ∧ sl L n i * p 0 + ic L n i ≤ p 1 ∧
      L ≤ p 1 ∧ p 1 ≤ 3*L := by
  have hn : 0 < n := by omega
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have a := lo_mono L hL n i 0 j hi (by omega) _ h1 h2
  have b := lo_mono L hL n i (j+1) n hi (by omega) _ h1 h2
  have c := ch_lo L hL n i hi _ h1 h2
  have hn' : (n:ℝ)/n = 1 := div_self (by positivity)
  rw [lo_eq L n i 0] at a
  rw [lo_eq L n i n, hn'] at b
  simp at a
  refine ⟨by linarith [nx_lo L hL n i], by linarith [nx_hi L hL n _ hi hn], by linarith,
    by linarith, by linarith⟩

lemma Tp_ecc (L : ℝ) (n i j : ℕ) (hi : i < n) (hj : j < n) (hLn : 4 * (n:ℝ) ≤ L) :
    ∃ (a' b' : Plane) (r : ℝ), 1 ≤ r ∧ Metric.closedBall a' r ⊆ Tp L n i j ∧
      Tp L n i j ⊆ Metric.closedBall b' (20 * r) := by
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by positivity
  have hL : 0 < L := by linarith
  have hw : nx L n (i+1) - nx L n i = 2*L/n := by rw [nx_succ]; ring
  have hs := abs_le.1 (sl_abs L hL n i hi)
  have key : ∀ j ≤ n, |ls L n i j| ≤ 1 := by
    intro j hj
    obtain ⟨a, b⟩ := frac_le n j hj hn
    unfold ls
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - (j:ℝ)/n)]
    nlinarith [sl_abs L hL n i hi, abs_nonneg (sl L n i)]
  apply Tz_ecc
  · rw [hw, le_div_iff₀ hn']; linarith
  · exact key j hj.le
  · exact key (j+1) hj
  · intro x h1 h2
    have a := ch_hi L hL n i hi x h1 h2
    rw [lo_succ, hw]
    have : 2*L/n/2 = 1/(n:ℝ) * L := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left (by linarith : L ≤ 3*L - (sl L n i * x + ic L n i))
      (by positivity : 0 ≤ 1/(n:ℝ))
    linarith
  · intro x h1 h2
    have a := ch_lo L hL n i hi x h1 h2
    rw [lo_succ, hw]
    have : 3*(2*L/n) = 1/(n:ℝ) * (6*L) := by field_simp; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left (by linarith : 3*L - (sl L n i * x + ic L n i) ≤ 6*L)
      (by positivity : 0 ≤ 1/(n:ℝ))
    linarith

lemma Tp_ball (L : ℝ) (hL : 0 < L) (n i j : ℕ) (hi : i < n) :
    ¬ Tp L n i j ⊆ Metric.closedBall 0 (2*L) := by
  intro h
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by positivity
  have hs := nx_succ L n i
  have hw : 0 < 2*L/n := by positivity
  have m := lo_mono L hL n i j (j+1) hi (by omega) (nx L n i) le_rfl (by linarith)
  have m' := lo_mono L hL n i 0 j hi (by omega) (nx L n i) le_rfl (by linarith)
  have hh := ht_sq L _ (nx_lo L hL n i) (nx_hi L hL n i hi.le hn)
  have hh2 := ht_hi L _ (nx_lo L hL n i) (nx_hi L hL n i hi.le hn)
  have h0 := ht_nonneg L (nx L n i)
  have hm : (!₂[nx L n i, ls L n i (j+1) * nx L n i + lc L n i (j+1)] : Plane) ∈ Tp L n i j := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have := h hm
  rw [mem_ball' _ _ _ (by linarith)] at this
  have s := lo_succ L n i j (nx L n i)
  rw [lo_eq L n i 0] at m'
  simp only [ch_left] at s m'
  simp at this m'
  have pos : 0 < (1:ℝ)/n * (3*L - ht L (nx L n i)) := mul_pos (by positivity) (by linarith)
  have gt : ht L (nx L n i) < ls L n i (j+1) * nx L n i + lc L n i (j+1) := by linarith
  nlinarith

noncomputable def ann (L : ℝ) (n : ℕ) : Fin 4 ⊕ (Fin n × Fin n) → Set Plane
  | .inl a => ![Tz L (3*L) 0 (-3*L) 0 (3*L), Tz (-3*L) (-L) 0 (-3*L) 0 (3*L),
      Tz (-L) L 0 (-3*L) 0 (-L), Pp L n] a
  | .inr q => Tp L n q.1 q.2

def Reg (L : ℝ) : Fin 4 → Set Plane :=
  ![{p | L ≤ p 0}, {p | p 0 ≤ -L}, {p | -L ≤ p 0 ∧ p 0 ≤ L ∧ p 1 ≤ -L},
    {p | -L ≤ p 0 ∧ p 0 ≤ L ∧ L ≤ p 1}]

def ty (n : ℕ) : Fin 4 ⊕ (Fin n × Fin n) → Fin 4
  | .inl a => a
  | .inr _ => 3

lemma ann_reg (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) (q) : ann L n q ⊆ Reg L (ty n q) := by
  rcases q with a | ⟨i, j⟩
  · fin_cases a
    · rintro p ⟨h1, h2, h3, h4⟩; exact h1
    · rintro p ⟨h1, h2, h3, h4⟩; exact h2
    · rintro p ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by linarith⟩
    · intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := Pp_top L hL n hn p hp
      exact ⟨h1, h2, h3⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := Tp_bd L hL n i j i.2 j.2 p hp
    exact ⟨h1, h2, h4⟩

def Bx (L : ℝ) : Set Plane := Tz (-L) L 0 (-L) 0 L

lemma ann_box (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) (q) : ann L n q ⊆ Bx (3*L) := by
  rcases q with a | ⟨i, j⟩
  · fin_cases a
    · rintro p ⟨h1, h2, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro p ⟨h1, h2, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro p ⟨h1, h2, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := Pp_top L hL n hn p hp
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := Tp_bd L hL n i j i.2 j.2 p hp
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma box_reg (L : ℝ) (A B : Set Plane) (a : Fin 4) (hA : A ⊆ Bx L) (hB : B ⊆ Reg L a) :
    Disjoint (interior A) (interior B) := by
  fin_cases a
  · refine sep _ _ 1 0 L (by norm_num) (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨h1, h2, h3, h4⟩ := hA hp; linarith
    · have : L ≤ p 0 := hB hp
      linarith
  · refine sep _ _ (-1) 0 L (by norm_num) (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨h1, h2, h3, h4⟩ := hA hp; linarith
    · have : p 0 ≤ -L := hB hp
      linarith
  · refine sep _ _ 0 (-1) L (by norm_num) (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨h1, h2, h3, h4⟩ := hA hp; linarith
    · obtain ⟨h1, h2, h3⟩ : -L ≤ p 0 ∧ p 0 ≤ L ∧ p 1 ≤ -L := hB hp
      linarith
  · refine sep _ _ 0 1 L (by norm_num) (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨h1, h2, h3, h4⟩ := hA hp; linarith
    · obtain ⟨h1, h2, h3⟩ : -L ≤ p 0 ∧ p 0 ≤ L ∧ L ≤ p 1 := hB hp
      linarith

lemma reg_reg (L : ℝ) (hL : 0 < L) (A B : Set Plane) (a b : Fin 4) (hab : a < b)
    (hA : A ⊆ Reg L a) (hB : B ⊆ Reg L b) : Disjoint (interior A) (interior B) := by
  have hb : a = 0 ∨ a = 1 ∨ (a = 2 ∧ b = 3) := by omega
  rcases hb with rfl | rfl | ⟨rfl, rfl⟩
  · refine sep _ _ (-1) 0 (-L) (by norm_num) (fun p hp => ?_) (fun p hp => ?_)
    · have : L ≤ p 0 := hA hp
      linarith
    · have h := hB hp
      have : p 0 ≤ L := by
        fin_cases b
        · simp at hab
        · have : p 0 ≤ -L := h
          linarith
        · exact h.2.1
        · exact h.2.1
      linarith
  · refine sep _ _ 1 0 (-L) (by norm_num) (fun p hp => ?_) (fun p hp => ?_)
    · have : p 0 ≤ -L := hA hp
      linarith
    · have h := hB hp
      have : -L ≤ p 0 := by
        fin_cases b
        · simp at hab
        · simp at hab
        · exact h.1
        · exact h.1
      linarith
  · refine sep _ _ 0 1 0 (by norm_num) (fun p hp => ?_) (fun p hp => ?_)
    · have : p 1 ≤ -L := (hA hp).2.2
      linarith
    · have : L ≤ p 1 := (hB hp).2.2
      linarith

lemma Pp_Tp (L : ℝ) (hL : 0 < L) (n i j : ℕ) (hi : i < n) (hj : j < n) :
    Disjoint (interior (Pp L n)) (interior (Tp L n i j)) := by
  refine sep _ _ (-sl L n i) 1 (ic L n i) (by positivity) (fun p hp => ?_) (fun p hp => ?_)
  · have := (Pp_half L hL n i hi hp).2.2.2; linarith
  · have := (Tp_bd L hL n i j hi hj p hp).2.2.1; linarith

lemma Tp_Tp (L : ℝ) (hL : 0 < L) (n i j i' j' : ℕ) (hi : i < n)
    (h : i < i' ∨ (i = i' ∧ j < j')) :
    Disjoint (interior (Tp L n i j)) (interior (Tp L n i' j')) := by
  rcases h with h | ⟨rfl, h⟩
  · refine sep _ _ 1 0 (nx L n (i+1)) (by norm_num) (fun p hp => ?_) (fun p hp => ?_)
    · have := hp.2.1; linarith
    · have := hp.1
      have := nx_mono L hL n (i+1) i' h
      linarith
  · refine sep _ _ (-ls L n i (j+1)) 1 (lc L n i (j+1)) (by positivity)
      (fun p hp => ?_) (fun p hp => ?_)
    · have := hp.2.2.2; linarith
    · have := lo_mono L hL n i (j+1) j' hi h _ hp.1 hp.2.1
      have := hp.2.2.1
      linarith

lemma ann_disj (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) (q q') (h : q ≠ q') :
    Disjoint (interior (ann L n q)) (interior (ann L n q')) := by
  rcases lt_trichotomy (ty n q) (ty n q') with h1 | h1 | h1
  · exact reg_reg L hL _ _ _ _ h1 (ann_reg L hL n hn q) (ann_reg L hL n hn q')
  · rcases q with a | ⟨i, j⟩ <;> rcases q' with a' | ⟨i', j'⟩
    · exact absurd (congrArg Sum.inl h1) h
    · have : a = 3 := h1
      subst this
      exact Pp_Tp L hL n i' j' i'.2 j'.2
    · have : 3 = a' := h1
      subst this
      exact (Pp_Tp L hL n i j i.2 j.2).symm
    · have hne : ¬ ((i:ℕ) = i' ∧ (j:ℕ) = j') := by
        rintro ⟨h1, h2⟩
        exact h (by rw [Fin.ext h1, Fin.ext h2])
      have : ((i:ℕ) < i' ∨ ((i:ℕ) = i' ∧ (j:ℕ) < j')) ∨ ((i':ℕ) < i ∨ ((i':ℕ) = i ∧ (j':ℕ) < j)) := by
        omega
      rcases this with h | h
      · exact Tp_Tp L hL n i j i' j' i.2 h
      · exact (Tp_Tp L hL n i' j' i j i'.2 h).symm
  · exact (reg_reg L hL _ _ _ _ h1 (ann_reg L hL n hn q') (ann_reg L hL n hn q)).symm

lemma ann_cov (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) (p : Plane) (h : p ∈ Bx (3*L))
    (h' : p ∉ Bx L) : ∃ q, p ∈ ann L n q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases c1 : L ≤ p 0
  · exact ⟨.inl 0, c1, h2, by linarith, by linarith⟩
  by_cases c2 : p 0 ≤ -L
  · exact ⟨.inl 1, by linarith, c2, by linarith, by linarith⟩
  push Not at c1 c2
  by_cases c3 : p 1 ≤ -L
  · exact ⟨.inl 2, c2.le, c1.le, by linarith, by linarith⟩
  by_cases c4 : L ≤ p 1
  · obtain ⟨i, hi, a, b⟩ := grid_x L hL n hn (p 0) c2.le c1.le
    by_cases c5 : p 1 ≤ sl L n i * p 0 + ic L n i
    · exact ⟨.inl 3, Pp_mem L hL n i hi p a b c4 c5⟩
    · push Not at c5
      have hn' : (0:ℝ) < n := by positivity
      have hc := ch_hi L hL n i hi _ a b
      set c := sl L n i * p 0 + ic L n i with hcdef
      have hd : 0 < 3*L - c := by linarith
      obtain ⟨j, hj, u, v⟩ := grid n hn ((p 1 - c)*n/(3*L-c))
        (div_nonneg (mul_nonneg (by linarith) hn'.le) hd.le)
        (by rw [div_le_iff₀ hd]; nlinarith)
      rw [le_div_iff₀ hd] at u
      rw [div_le_iff₀ hd] at v
      refine ⟨.inr (⟨i, hi⟩, ⟨j, hj⟩), a, b, ?_, ?_⟩
      · show ls L n i j * p 0 + lc L n i j ≤ p 1
        rw [lo_eq, ← hcdef]
        have : (j:ℝ)/n*(3*L-c) ≤ p 1 - c := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hn']; linarith
        linarith
      · show p 1 ≤ ls L n i (j+1) * p 0 + lc L n i (j+1)
        rw [lo_eq, ← hcdef]
        have : p 1 - c ≤ ((j+1:ℕ):ℝ)/n*(3*L-c) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hn']; push_cast; linarith
        linarith
  · push Not at c3 c4
    exact absurd ⟨c2.le, c1.le, by linarith, by linarith⟩ h'

lemma ann_ecc (L : ℝ) (n : ℕ) (hn : 0 < n) (hLn : 4 * (n:ℝ) ≤ L) (q) :
    ∃ (a' b' : Plane) (r : ℝ), 1 ≤ r ∧ Metric.closedBall a' r ⊆ ann L n q ∧
      ann L n q ⊆ Metric.closedBall b' (20 * r) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases q with a | ⟨i, j⟩
  · fin_cases a
    · apply Tz_ecc <;> intros <;> first | linarith | simp
    · apply Tz_ecc <;> intros <;> first | linarith | simp
    · apply Tz_ecc <;> intros <;> first | linarith | simp
    · exact Pp_ecc L (by linarith) n hn
  · exact Tp_ecc L n i j i.2 j.2 hLn

lemma ann_convex (L : ℝ) (n : ℕ) (q) : Convex ℝ (ann L n q) := by
  rcases q with a | ⟨i, j⟩
  · fin_cases a
    · exact Tz_convex _ _ _ _ _ _
    · exact Tz_convex _ _ _ _ _ _
    · exact Tz_convex _ _ _ _ _ _
    · exact convex_convexHull _ _
  · exact Tz_convex _ _ _ _ _ _

lemma ann_closed (L : ℝ) (n : ℕ) (q) : IsClosed (ann L n q) := by
  rcases q with a | ⟨i, j⟩
  · fin_cases a
    · exact Tz_closed _ _ _ _ _ _
    · exact Tz_closed _ _ _ _ _ _
    · exact Tz_closed _ _ _ _ _ _
    · exact ((Pg_fin L n).isCompact_convexHull (𝕜 := ℝ)).isClosed
  · exact Tz_closed _ _ _ _ _ _

lemma ann_ball (L : ℝ) (hL : 0 < L) (n : ℕ) (q) (h : ann L n q ⊆ Metric.closedBall 0 (2*L)) :
    q = .inl 3 := by
  rcases q with a | ⟨i, j⟩
  · fin_cases a
    · exfalso
      have hm : (!₂[3*L, 0] : Plane) ∈ ann L n (.inl 0) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      have := h hm
      rw [mem_ball' _ _ _ (by linarith)] at this
      simp at this; nlinarith
    · exfalso
      have hm : (!₂[-3*L, 0] : Plane) ∈ ann L n (.inl 1) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      have := h hm
      rw [mem_ball' _ _ _ (by linarith)] at this
      simp at this; nlinarith
    · exfalso
      have hm : (!₂[0, -3*L] : Plane) ∈ ann L n (.inl 2) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      have := h hm
      rw [mem_ball' _ _ _ (by linarith)] at this
      simp at this; nlinarith
    · rfl
  · exact absurd h (Tp_ball L hL n i j i.2)

lemma reg_ball (L R : ℝ) (hR : 0 ≤ R) (hRL : R < L) (a : Fin 4) (p : Plane) (hp : p ∈ Reg L a) :
    p ∉ Metric.closedBall (0 : Plane) R := by
  rw [mem_ball' _ _ _ hR]
  simp
  fin_cases a
  · have : L ≤ p 0 := hp
    nlinarith [sq_nonneg (p 1)]
  · have : p 0 ≤ -L := hp
    nlinarith [sq_nonneg (p 1)]
  · have : p 1 ≤ -L := hp.2.2
    nlinarith [sq_nonneg (p 0)]
  · have : L ≤ p 1 := hp.2.2
    nlinarith [sq_nonneg (p 0)]

abbrev Idx (n : ℕ → ℕ) := Unit ⊕ (Σ k : ℕ, (Fin 4 ⊕ (Fin (n k) × Fin (n k))))

noncomputable def LL (k : ℕ) : ℝ := 4 * 3^k

lemma LL_pos (k : ℕ) : 0 < LL k := by unfold LL; positivity
lemma LL_succ (k : ℕ) : LL (k+1) = 3 * LL k := by unfold LL; ring
lemma LL_mono (j k : ℕ) (h : j ≤ k) : LL j ≤ LL k := by
  unfold LL
  have : (3:ℝ)^j ≤ 3^k := pow_le_pow_right₀ (by norm_num) h
  linarith

noncomputable def tl (n : ℕ → ℕ) : Idx n → Set Plane
  | .inl _ => Bx (LL 0)
  | .inr q => ann (LL q.1) (n q.1) q.2

lemma Bx_mono (L L' : ℝ) (h : L ≤ L') : Bx L ⊆ Bx L' := by
  rintro p ⟨h1, h2, h3, h4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma tl_disj (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (q q' : Idx n) (h : q ≠ q') :
    Disjoint (interior (tl n q)) (interior (tl n q')) := by
  have cr : ∀ j k x y, j < k → Disjoint (interior (ann (LL j) (n j) x)) (interior (ann (LL k) (n k) y)) := by
    intro j k x y hjk
    refine box_reg (LL k) _ _ _ ((ann_box _ (LL_pos j) _ (hn j) x).trans (Bx_mono _ _ ?_))
      (ann_reg _ (LL_pos k) _ (hn k) y)
    rw [← LL_succ]; exact LL_mono _ _ hjk
  have c0 : ∀ k y, Disjoint (interior (Bx (LL 0))) (interior (ann (LL k) (n k) y)) := by
    intro k y
    exact box_reg (LL k) _ _ _ (Bx_mono _ _ (LL_mono _ _ (by omega)))
      (ann_reg _ (LL_pos k) _ (hn k) y)
  rcases q with _ | ⟨k, x⟩ <;> rcases q' with _ | ⟨k', x'⟩
  · exact absurd rfl h
  · exact c0 _ _
  · exact (c0 _ _).symm
  · rcases lt_trichotomy k k' with hk | rfl | hk
    · exact cr _ _ _ _ hk
    · exact ann_disj _ (LL_pos _) _ (hn _) _ _ (fun e => h (by
        have e' : x = x' := e
        rw [e']))
    · exact (cr _ _ _ _ hk).symm

lemma tl_ecc (n : ℕ → ℕ) (hn : ∀ k, 0 < n k ∧ n k ≤ 3^k) (q : Idx n) :
    ∃ (a' b' : Plane) (r : ℝ), 1 ≤ r ∧ Metric.closedBall a' r ⊆ tl n q ∧
      tl n q ⊆ Metric.closedBall b' (20 * r) := by
  rcases q with _ | ⟨k, x⟩
  · have : LL 0 = 4 := by simp [LL]
    show ∃ (a' b' : Plane) (r : ℝ), 1 ≤ r ∧ Metric.closedBall a' r ⊆ Bx (LL 0) ∧
      Bx (LL 0) ⊆ Metric.closedBall b' (20 * r)
    rw [this]
    apply Tz_ecc <;> intros <;> first | linarith | simp
  · refine ann_ecc _ _ (hn k).1 ?_ x
    have : (n k : ℝ) ≤ 3^k := by exact_mod_cast (hn k).2
    unfold LL; linarith

lemma tl_cov (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (p : Plane) : ∃ q, p ∈ tl n q := by
  classical
  have hex : ∃ k, p ∈ Bx (LL k) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (|p 0| + |p 1|)
    have h3 : (k:ℝ) < 3^k := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
    have a := abs_nonneg (p 0)
    have b := abs_nonneg (p 1)
    have a1 := le_abs_self (p 0)
    have a2 := neg_abs_le (p 0)
    have b1 := le_abs_self (p 1)
    have b2 := neg_abs_le (p 1)
    have : |p 0| + |p 1| ≤ LL k := by unfold LL; linarith
    exact ⟨k, by linarith, by linarith, by linarith, by linarith⟩
  have h1 := Nat.find_spec hex
  have h2 := fun m => Nat.find_min hex (m := m)
  rcases hk : Nat.find hex with _ | k
  · rw [hk] at h1; exact ⟨.inl (), h1⟩
  · rw [hk] at h1 h2
    rw [LL_succ] at h1
    obtain ⟨q, hq⟩ := ann_cov (LL k) (LL_pos k) (n k) (hn k) p h1 (h2 k (by omega))
    exact ⟨.inr ⟨k, q⟩, hq⟩

def Fs (n : ℕ → ℕ) (k : ℕ) : Finset (Idx n) :=
  insert (.inl ()) (insert (.inr ⟨k, .inl 3⟩)
    (((Finset.range k).sigma (fun _ => Finset.univ)).image Sum.inr))

lemma arith3 (a b c S : ℕ) (h0 : c ≤ b + 1) (h1 : b ≤ a + 1) (h2 : a ≤ S) : c ≤ 2 + S := by omega

lemma Fs_card (n : ℕ → ℕ) (k : ℕ) :
    (Fs n k).card ≤ 2 + ∑ j ∈ Finset.range k, (4 + n j * n j) := by
  unfold Fs
  refine arith3 _ _ _ _ (Finset.card_insert_le _ _) (Finset.card_insert_le _ _) ?_
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_sigma]
  refine le_of_eq (Finset.sum_congr rfl (fun j _ => ?_))
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma Fs_mem (n : ℕ → ℕ) (hn : ∀ k, 0 < n k ∧ n k ≤ 3^k) (k : ℕ) (q : Idx n)
    (h : tl n q ⊆ Metric.closedBall 0 (2 * LL k)) : q ∈ Fs n k := by
  obtain ⟨a, _, r, hr, ha, _⟩ := tl_ecc n hn q
  have ham := ha (Metric.mem_closedBall_self (by linarith))
  rcases q with _ | ⟨j, x⟩
  · simp [Fs]
  · rcases lt_trichotomy j k with hj | rfl | hj
    · simp [Fs, hj]
    · have := ann_ball _ (LL_pos j) _ x h
      subst this
      simp [Fs]
    · exfalso
      have e : 3 * LL k ≤ LL j := by rw [← LL_succ]; exact LL_mono _ _ hj
      have := LL_pos k
      exact reg_ball (LL j) (2 * LL k) (by linarith) (by linarith) _ a
        (ann_reg _ (LL_pos j) _ (hn j).1 x ham) (h ham)

lemma mean_lb (T : Tiling 1 20) (R : ℝ) (S : Finset ℕ)
    (h : ∀ i, T.tiles i ⊆ Metric.closedBall 0 R → i ∈ S) (p : ℕ)
    (hp : T.tiles p ⊆ Metric.closedBall 0 R) (N : ℕ) (hN : N ≤ sideCount (T.tiles p)) :
    (N:ℝ) / S.card ≤ meanSides T R := by
  classical
  have hfin : {i : ℕ | T.tiles i ⊆ Metric.closedBall 0 R}.Finite := S.finite_toSet.subset h
  unfold meanSides
  simp only [dif_pos hfin]
  have hpm : p ∈ hfin.toFinset := by simpa using hp
  have h1 : (sideCount (T.tiles p) : ℝ) ≤ ∑ i ∈ hfin.toFinset, (sideCount (T.tiles i) : ℝ) :=
    Finset.single_le_sum (f := fun i => (sideCount (T.tiles i) : ℝ)) (fun i _ => by positivity) hpm
  have h2 : hfin.toFinset.card ≤ S.card := Finset.card_le_card (fun i hi => h i (by simpa using hi))
  have h3 : 0 < hfin.toFinset.card := Finset.card_pos.2 ⟨p, hpm⟩
  have h4 : (N:ℝ) ≤ sideCount (T.tiles p) := by exact_mod_cast hN
  apply div_le_div₀ (Finset.sum_nonneg (fun i _ => by positivity)) (h4.trans h1)
    (by exact_mod_cast h3) (by exact_mod_cast h2)

lemma tl_closed (n : ℕ → ℕ) (q : Idx n) : IsClosed (tl n q) := by
  rcases q with _ | ⟨k, x⟩
  · exact Tz_closed _ _ _ _ _ _
  · exact ann_closed _ _ _

lemma tl_convex (n : ℕ → ℕ) (q : Idx n) : Convex ℝ (tl n q) := by
  rcases q with _ | ⟨k, x⟩
  · exact Tz_convex _ _ _ _ _ _
  · exact ann_convex _ _ _

lemma tiling_exists (n : ℕ → ℕ) (hn : ∀ k, 0 < n k ∧ n k ≤ 3^k) (e : Idx n ≃ ℕ) :
    ∃ T : Tiling 1 20, ∀ i, T.tiles i = tl n (e.symm i) := by
  refine ⟨⟨fun i => tl n (e.symm i), ?_, ?_, ?_, ?_, ?_⟩, fun i => rfl⟩
  · intro i
    obtain ⟨_, b, r, _, _, hb⟩ := tl_ecc n hn (e.symm i)
    exact (isCompact_closedBall b (20*r)).of_isClosed_subset (tl_closed n _) hb
  · intro i
    exact tl_convex n _
  · intro x
    obtain ⟨q, hq⟩ := tl_cov n (fun k => (hn k).1) x
    refine ⟨e q, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact hq
  · intro i j hij
    exact tl_disj n (fun k => (hn k).1) _ _ (fun h => hij (e.symm.injective h))
  · exact fun i => tl_ecc n hn (e.symm i)

lemma idx_equiv (n : ℕ → ℕ) : Nonempty (Idx n ≃ ℕ) := by
  have hinf : Infinite (Idx n) := Infinite.of_injective
    (fun k : ℕ => (Sum.inr ⟨k, .inl 0⟩ : Idx n)) (by
      intro a b h
      have := Sum.inr.inj h
      exact congrArg Sigma.fst this)
  obtain ⟨hden⟩ := nonempty_denumerable (Idx n)
  exact ⟨Denumerable.eqv (Idx n)⟩

end Prove2MeConvexTilingSideAverages.Proof_unbounded_upper_mean

open Prove2MeConvexTilingSideAverages.Proof_unbounded_upper_mean

theorem Prove2MeConvexTilingSideAverages.unbounded_upper_mean :
    ∃ T : Tiling 1 20, ∀ M R₀ : ℝ, 0 < R₀ →
      ∃ R : ℝ, R₀ ≤ R ∧ M < meanSides T R := by
  classical
  obtain ⟨n, hn, hbig⟩ := seq_exists
  obtain ⟨e⟩ := idx_equiv n
  obtain ⟨T, hT⟩ := tiling_exists n hn e
  refine ⟨T, fun M R₀ hR => ?_⟩
  obtain ⟨M', hM'⟩ := exists_nat_ge M
  obtain ⟨K, hK⟩ := exists_nat_ge R₀
  obtain ⟨k, hk, hb⟩ := hbig M' K
  have hL := LL_pos k
  have hp : T.tiles (e (.inr ⟨k, .inl 3⟩)) = Pp (LL k) (n k) := by
    rw [hT, Equiv.symm_apply_apply]; rfl
  refine ⟨2 * LL k, ?_, ?_⟩
  · have h3 : (k:ℝ) < 3^k := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
    have : (K:ℝ) ≤ k := by exact_mod_cast hk
    unfold LL; linarith
  · have hm := mean_lb T (2 * LL k) ((Fs n k).image e)
      (fun i hi => Finset.mem_image.2 ⟨e.symm i, Fs_mem n hn k _ (by rw [← hT]; exact hi),
        e.apply_symm_apply i⟩)
      (e (.inr ⟨k, .inl 3⟩))
      (by rw [hp]; exact Pp_ball _ hL _ (hn k).1) (n k)
      (by rw [hp]; exact Pp_sides _ hL _ (hn k).1)
    refine lt_of_lt_of_le ?_ hm
    have hc0 : 0 < ((Fs n k).image e).card :=
      Finset.card_pos.2 ⟨e (.inl ()), Finset.mem_image_of_mem _ (by simp [Fs])⟩
    have hc := (Finset.card_image_le (s := Fs n k) (f := e)).trans (Fs_card n k)
    generalize ((Fs n k).image e).card = c at hc0 hc ⊢
    rw [lt_div_iff₀ (by exact_mod_cast hc0)]
    have h1 : M' * c < n k := lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hb
    have h2 : (M':ℝ) * c < n k := by exact_mod_cast h1
    refine lt_of_le_of_lt ?_ h2
    exact mul_le_mul_of_nonneg_right hM' (Nat.cast_nonneg _)
