-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeButterflyCut.Proof_sharp_cut_bound.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeButterflyCut

open scoped Classical

open Prove2MeButterflyCut

namespace Prove2MeButterflyCut.Proof_sharp_cut_bound

lemma transfer {V : Type*} (B : Finset V) (R : V → V → Prop) (hR : ∀ v w, R v w → R w v)
    (N : ℝ) (hN : 0 < N) (q F H : V → ℝ)
    (hq : ∀ v ∈ B, q v = ((B.filter (R v)).card : ℝ) / N)
    (h : ∀ v ∈ B, ∀ w ∈ B, R v w → F v ≤ H w) :
    ∑ v ∈ B, q v * F v ≤ ∑ v ∈ B, q v * H v := by
  have e : ∀ K : V → ℝ, ∑ v ∈ B, q v * K v = ∑ v ∈ B, ∑ w ∈ B, if R v w then K v / N else 0 := by
    intro K
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hq v hv]
    ring
  rw [e F, e H, Finset.sum_comm (s := B) (t := B) (f := fun v w => if R v w then H v / N else 0)]
  refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => ?_
  by_cases hvw : R v w
  · rw [if_pos hvw, if_pos (hR _ _ hvw)]
    exact div_le_div_of_nonneg_right (h v hv w hw hvw) hN.le
  · rw [if_neg hvw, if_neg (fun h' => hvw (hR _ _ h'))]

lemma cost_nonpos {V : Type*} (B : Finset V) (R : V → V → Prop) (hR : ∀ v w, R v w → R w v)
    (N : ℝ) (hN : 0 < N) (q m z : V → ℝ)
    (hq : ∀ v ∈ B, q v = ((B.filter (R v)).card : ℝ) / N)
    (hz : ∀ v ∈ B, q v = z v + m v) (hm : ∀ v ∈ B, 0 ≤ m v)
    (he : ∀ v ∈ B, ∀ w ∈ B, R v w → z v + z w ≤ 0) :
    ∑ v ∈ B, z v ≤ ∑ v ∈ B, m v := by
  have t := transfer B R hR N hN q (fun v => if 0 < z v then 1 else 0)
    (fun v => if z v < 0 then 1 else 0) hq (by
      intro v hv w hw h
      have := he v hv w hw h
      split_ifs <;> first | linarith | norm_num)
  have q0 : ∀ v ∈ B, 0 ≤ q v := fun v hv => by rw [hq v hv]; positivity
  have : ∑ v ∈ B, z v ≤ ∑ v ∈ B, (m v + q v * (if 0 < z v then 1 else 0) - q v * (if z v < 0 then 1 else 0)) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have h1 := hz v hv
    have h2 := hm v hv
    have h3 := q0 v hv
    split_ifs <;> linarith
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith

lemma cost_pos {V : Type*} (B : Finset V) (R : V → V → Prop) (hR : ∀ v w, R v w → R w v)
    (N : ℝ) (hN : 0 < N) (q m z : V → ℝ) (c s : ℝ) (hc : 0 < c) (hs0 : 0 ≤ s)
    (hq : ∀ v ∈ B, q v = ((B.filter (R v)).card : ℝ) / N)
    (hz : ∀ v ∈ B, q v = c + z v + m v) (hm : ∀ v ∈ B, 0 ≤ m v)
    (he : ∀ v ∈ B, ∀ w ∈ B, R v w → z v + z w ≤ 0)
    (hs : ∀ v ∈ B, z v ≤ s) (hs' : s = 0 ∨ ∃ v ∈ B, z v = s) :
    ∑ v ∈ B, z v ≤ s / (c + s) * ∑ v ∈ B, m v - 2 * N * s ^ 2 := by
  have fm : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (c + x) ≤ y / (c + y) := by
    intro x y hx hxy
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  set r : V → ℝ := fun v => min (max (- z v) 0) s with hr
  have r0 : ∀ v, 0 ≤ r v := fun v => le_min (le_max_right _ _) hs0
  have rs : ∀ v, r v ≤ s := fun v => min_le_right _ _
  have q0 : ∀ v ∈ B, 0 ≤ q v := fun v hv => by rw [hq v hv]; positivity
  have t := transfer B R hR N hN q (fun v => max (z v) 0 / (c + max (z v) 0))
    (fun v => r v / (c + r v)) hq (by
      intro v hv w hw h
      have h1 := he v hv w hw h
      refine fm _ _ (le_max_right _ _) (le_min ?_ (max_le (hs v hv) hs0))
      exact max_le_max (by linarith) le_rfl)
  have p : ∀ v ∈ B, z v + q v * (r v / (c + r v)) - q v * (max (z v) 0 / (c + max (z v) 0)) ≤
      s / (c + s) * m v - 2 * (r v ^ 2 / (c + r v)) := by
    intro v hv
    have h1 := hz v hv
    have h2 := hm v hv
    have h3 := q0 v hv
    have h4 := fm _ _ (r0 v) (rs v)
    have h5 := mul_le_mul_of_nonneg_right h4 h2
    rcases le_total 0 (z v) with h | h
    · have hr0 : r v = 0 := by
        simp only [hr]; rw [max_eq_right (by linarith), min_eq_left hs0]
      rw [hr0] at h5 ⊢
      rw [max_eq_left h]
      have : z v ≤ q v * (z v / (c + z v)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
        nlinarith
      simp at h5 ⊢
      linarith
    · rw [max_eq_right h]
      have ru : r v ≤ - z v := by
        simp only [hr]; rw [max_eq_left (by linarith)]; exact min_le_left _ _
      have hr' := r0 v
      have hp : 0 < c + r v := by linarith
      have : z v + q v * (r v / (c + r v)) ≤ r v / (c + r v) * m v - 2 * (r v ^ 2 / (c + r v)) := by
        rw [h1]
        have e : r v / (c + r v) * m v - 2 * (r v ^ 2 / (c + r v)) - (z v + (c + z v + m v) * (r v / (c + r v))) = (c + 2 * r v) * (- z v - r v) / (c + r v) := by
          field_simp
          ring
        have : 0 ≤ (c + 2 * r v) * (- z v - r v) / (c + r v) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) hp.le
        linarith
      simp
      linarith
  have p' := Finset.sum_le_sum p
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at p'
  have last : N * s ^ 2 ≤ ∑ v ∈ B, r v ^ 2 / (c + r v) := by
    have nn : ∀ v ∈ B, 0 ≤ r v ^ 2 / (c + r v) := fun v _ =>
      div_nonneg (sq_nonneg _) (by linarith [r0 v])
    rcases hs' with h | ⟨v, hv, h⟩
    · rw [h]; simpa using Finset.sum_nonneg nn
    · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (R v) B) (fun i hi _ => nn i hi))
      have : ∀ w ∈ B.filter (R v), r w ^ 2 / (c + r w) = s ^ 2 / (c + s) := by
        intro w hw
        rw [Finset.mem_filter] at hw
        have h1 := he v hv w hw.1 hw.2
        have : r w = s := min_eq_right (le_trans (by linarith) (le_max_left _ _))
        rw [this]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      have h1 := hz v hv
      have h2 := hm v hv
      have h3 : (c + s) * N ≤ ((B.filter (R v)).card : ℝ) := by
        rw [← le_div_iff₀ hN, ← hq v hv]; linarith
      have hp : 0 < c + s := by linarith
      calc N * s ^ 2 = (c + s) * N * (s ^ 2 / (c + s)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

lemma alg_mid (L a c y : ℝ) (h1 : 1495/1000 ≤ L) (h2 : L ≤ 152/100) (hy1 : 1.46387722696 < y)
    (hy2 : y < 1.46387722697) (hc : 0 ≤ c) (hc' : c ≤ 1/2) :
    0 ≤ L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2 := by
  have k0 : 0 ≤ (6-4*y)*L - (y-1)^2 := by nlinarith
  have k1 : 1/10 - 6*(L-152/100) ≤ -4*L*(2*L+1) + 2*(L+2)*(2*L-1+y) := by nlinarith
  have k2 : -53/100 + 30 * (L-1495/1000) ≤ 8*L*(2*L+1)*(L-1)^2 - (L+2)^2 := by
    obtain ⟨t, ht⟩ : ∃ t, t = L - 1495/1000 := ⟨_, rfl⟩
    have hL : L = t + 1495/1000 := by linarith
    have ht0 : 0 ≤ t := by linarith
    subst hL
    have : 0 ≤ t^2 := by positivity
    have : 0 ≤ t^3 := by positivity
    have : 0 ≤ t^4 := by positivity
    nlinarith
  have e : 4*(2*L+1)*(L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2) =
     (2*(2*L+1)*a - (2*L-1+y-(L+2)*c))^2 + ((6-4*y)*L - (y-1)^2) + ((-4*L*(2*L+1) + 2*(L+2)*(2*L-1+y)) + (8*L*(2*L+1)*(L-1)^2 - (L+2)^2)*c)*c := by ring
  have h3 : 0 ≤ (-4*L*(2*L+1) + 2*(L+2)*(2*L-1+y)) + (8*L*(2*L+1)*(L-1)^2 - (L+2)^2)*c := by
    have a2 := mul_le_mul_of_nonneg_right k2 hc
    have : 0 ≤ (L-1495/1000)*c := mul_nonneg (by linarith) hc
    nlinarith
  have : 0 ≤ 4*(2*L+1)*(L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2) := by
    rw [e]
    have := mul_nonneg h3 hc
    have := sq_nonneg (2*(2*L+1)*a - (2*L-1+y-(L+2)*c))
    linarith
  exact nonneg_of_mul_nonneg_right this (by linarith)

lemma alg_hi (L a c y : ℝ) (h1 : 1 ≤ L) (h2 : L ≤ 152/100) (hy1 : 1.46387722696 < y)
    (hy2 : y < 1.46387722697) (hc : 0 ≤ c) (hac : a + c = (y-1/2)/2) :
    0 ≤ L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = L - 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (3/2-y)/2 := ⟨_, rfl⟩
  have hL : L = r + 1 := by linarith
  have hY : y = 3/2 - 2*d := by linarith
  have ha : a = 1/2 - d - c := by linarith
  have hd1 : 0.018 < d := by linarith
  have hd2 : d < 0.0181 := by linarith
  have e : L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2 =
     r*(1+2*r+2*r^2)*c^2 + (d - r*(1/2-3*d))*c + d*(1/2+d+2*r*d) := by
    rw [hL, hY, ha]; ring
  rw [e]
  have r0 : 0 ≤ r := by linarith
  have r1 : r ≤ 0.52 := by linarith
  have t1 : 0 ≤ r*c^2*(1+2*r+2*r^2 - 4.8*r) := mul_nonneg (by positivity) (by nlinarith [sq_nonneg (r-0.7)])
  have t2 : 0 ≤ (d - r*(1/2-3*d) + 0.415*r)*c := mul_nonneg (by nlinarith) hc
  have t3 : 0.0093 ≤ d*(1/2+d+2*r*d) := by
    have : 0 ≤ r*d := by positivity
    nlinarith
  nlinarith [sq_nonneg (r*c - 0.0432)]

lemma alg_lo (L a c y : ℝ) (h1 : 1 ≤ L) (hy1 : 1.46387722696 < y)
    (hy2 : y < 1.46387722697) (hac : 1 + a + 2*c = y) :
    0 ≤ L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2 := by
  have hc : c = (y-1-a)/2 := by linarith
  have e : L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2 =
     L*(1/2 - (1-a)*(3*a+y-1)/2) + 2*L*(L-1)^2*c^2 := by
    rw [hc]; ring
  rw [e]
  have : 0 ≤ 1/2 - (1-a)*(3*a+y-1)/2 := by nlinarith [sq_nonneg (a - (4-y)/6)]
  positivity

lemma alg_zero (L a y : ℝ) (h1 : 1 ≤ L) (hy1 : 1.46387722696 < y)
    (hy2 : y < 1.46387722697) (ha : y - 1 ≤ a) :
    0 ≤ L/2 - 2*L*a*(1-a) - L*(1-a)*0 + a*(1+a+2*0-y) + 2*L*(L-1)^2*0^2 := by
  have : 0 ≤ L * (1-2*a)^2 := by positivity
  have : 0 ≤ a*(1+a-y) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma bern_l (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 0.495) :
    0 ≤ (0.14449*(t+1) - 0.21520) + (-4*(t+1)^2 + 4.92775*(t+1) + 1.8555)*(0.0349 - 0.092*((t+1)-1.3)) + (8*(t+1)*(2*(t+1)+1)*((t+1)-1)^2 - ((t+1)+2)^2)*(0.0349 - 0.092*((t+1)-1.3))^2 := by
  have hu : 0 ≤ 0.495 - t := by linarith
  have e : (0.14449*(t+1) - 0.21520) + (-4*(t+1)^2 + 4.92775*(t+1) + 1.8555)*(0.0349 - 0.092*((t+1)-1.3)) + (8*(t+1)*(2*(t+1)+1)*((t+1)-1)^2 - ((t+1)+2)^2)*(0.0349 - 0.092*((t+1)-1.3))^2 =
    (1452520000000/313826716467)*(t^0*(0.495-t)^6) + (2118242120000/104608905489)*(t^1*(0.495-t)^5) + (3529535020400/104608905489)*(t^2*(0.495-t)^4) + (8398248647024/313826716467)*(t^3*(0.495-t)^3) + (26356651254308/2615222637225)*(t^4*(0.495-t)^2) + (21864534145984/13076113186125)*(t^5*(0.495-t)^1) + (1817191938460672/4903542444796875)*(t^6*(0.495-t)^0) := by ring
  rw [e]
  positivity

lemma bern_u (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 0.495) :
    0 ≤ (0.14449*(t+1) - 0.21520) + (-4*(t+1)^2 + 4.92775*(t+1) + 1.8555)*0.15 + (8*(t+1)*(2*(t+1)+1)*((t+1)-1)^2 - ((t+1)+2)^2)*0.15^2 := by
  have hu : 0 ≤ 0.495 - t := by linarith
  have e : (0.14449*(t+1) - 0.21520) + (-4*(t+1)^2 + 4.92775*(t+1) + 1.8555)*0.15 + (8*(t+1)*(2*(t+1)+1)*((t+1)-1)^2 - ((t+1)+2)^2)*0.15^2 =
    (15389600000/3169966833)*(t^0*(0.495-t)^5) + (53116852000/3169966833)*(t^1*(0.495-t)^4) + (56415188000/3169966833)*(t^2*(0.495-t)^3) + (16084040000/3169966833)*(t^3*(0.495-t)^2) + (747354424/3169966833)*(t^4*(0.495-t)^1) + (3351250424/3169966833)*(t^5*(0.495-t)^0) := by ring
  rw [e]
  positivity

lemma conc (K0 K1 K2 l u c : ℝ) (hK : K2 ≤ 0) (h1 : l ≤ c) (h2 : c ≤ u) (hlu : l < u)
    (e1 : 0 ≤ K0 + K1*l + K2*l^2) (e2 : 0 ≤ K0 + K1*u + K2*u^2) : 0 ≤ K0 + K1*c + K2*c^2 := by
  have m1 : 0 ≤ (c-l)*(u-c)*(-K2)*(u-l) := mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  have m2 := mul_nonneg e1 (show 0 ≤ u - c by linarith)
  have m3 := mul_nonneg e2 (show 0 ≤ c - l by linarith)
  have : 0 ≤ (u - l) * (K0 + K1*c+K2*c^2) := by linarith
  exact nonneg_of_mul_nonneg_right this (by linarith)

lemma crit_K (L c y : ℝ) (h1 : 1 ≤ L) (h2 : L ≤ 1495/1000) (hy1 : 1.46387722696 < y)
    (hy2 : y < 1.46387722697) (cu : c ≤ 0.15) (cl : 0.0349 - 0.092*(L-1.3) ≤ c) : 0 ≤ (6-4*y)*L - (y-1)^2 + (-4*L*(2*L+1) + 2*(L+2)*(2*L-1+y))*c + (8*L*(2*L+1)*(L-1)^2 - (L+2)^2)*c^2 := by
  have k0 : 0.14449*L - 0.21520 ≤ (6-4*y)*L - (y-1)^2 := by nlinarith
  have k1 : -4*L^2 + 4.92775*L + 1.8555 ≤ -4*L*(2*L+1) + 2*(L+2)*(2*L-1+y) := by nlinarith
  have hc0 : 0 ≤ c := by linarith
  have k3 := mul_le_mul_of_nonneg_right k1 hc0
  have k2 : (8*L*(2*L+1)*(L-1)^2 - (L+2)^2) ≤ 0 := by
    have a1 : (L-1)^2 ≤ 0.2451 := by nlinarith
    have a2 : 8*L*(2*L+1)*(L-1)^2 ≤ 8*L*(2*L+1)*0.2451 := mul_le_mul_of_nonneg_left a1 (by positivity)
    nlinarith
  have e1 := bern_l (L-1) (by linarith) (by linarith)
  have e2 := bern_u (L-1) (by linarith) (by linarith)
  rw [sub_add_cancel] at e1 e2
  have := conc _ _ _ _ _ c k2 cl cu (by linarith) e1 e2
  linarith

lemma alg_crit (L a c y : ℝ) (h1 : 1 ≤ L) (h2 : L ≤ 1495/1000) (hy1 : 1.46387722696 < y)
    (hy2 : y < 1.46387722697) (hc : 0 ≤ c) (hlo : y ≤ 1 + a + 2*c) (hhi : a + c ≤ (y-1/2)/2)
    (hw : L*(1-a) - 2*a = 4*L*(L-1)^2*c) :
    0 ≤ L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2 := by
  have e : 4*(2*L+1)*(L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2) =
     (2*(2*L+1)*a - (2*L-1+y-(L+2)*c))^2 + ((6-4*y)*L - (y-1)^2 + (-4*L*(2*L+1) + 2*(L+2)*(2*L-1+y))*c + (8*L*(2*L+1)*(L-1)^2 - (L+2)^2)*c^2) := by ring
  have ha : a*(L+2) = L - 4*L*(L-1)^2*c := by linarith
  have hp : (L-1)^2 ≤ 0.2451 := by nlinarith
  have hp0 : 0 ≤ (L-1)^2 := sq_nonneg _
  have hLp : L*(L-1)^2 ≤ 0.3665 := by nlinarith
  have hLp0 : 0 ≤ L*(L-1)^2 := by positivity
  have cu : c ≤ 0.15 := by
    by_contra hcon
    push Not at hcon
    have q1 : (a+c)*(L+2) ≤ 0.482*(L+2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have q2 : 0 ≤ (c-0.15)*(L+2-4*(L*(L-1)^2)) := mul_nonneg (by linarith) (by linarith)
    have q3 : 0 ≤ 0.668*L - 0.664 - 0.6*(L*(L-1)^2) := by nlinarith
    nlinarith
  have cl : 0.0349 - 0.092*(L-1.3) ≤ c := by
    have q1 : (y-1)*(L+2) ≤ (a+2*c)*(L+2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have q2 : 0 ≤ L*(L-1)^2*c := by positivity
    have q3 : 0.4638*(L+2) - L ≤ 2*c*(L+2) := by nlinarith
    have q4 : (0.0349 - 0.092*(L-1.3))*(2*(L+2)) ≤ 0.4638*(L+2) - L := by nlinarith [sq_nonneg (L-1.3)]
    have : (0.0349 - 0.092*(L-1.3))*(2*(L+2)) ≤ c*(2*(L+2)) := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
  have hK := crit_K L c y h1 h2 hy1 hy2 cu cl
  have : 0 ≤ 4*(2*L+1)*(L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2) := by
    rw [e]
    have := sq_nonneg (2*(2*L+1)*a - (2*L-1+y-(L+2)*c))
    linarith
  exact nonneg_of_mul_nonneg_right this (by linarith)

lemma alg_small (L a c y : ℝ) (h1 : 1 ≤ L) (h2 : L ≤ 1495/1000) (hy1 : 1.46387722696 < y)
    (hy2 : y < 1.46387722697) (hc : 0 ≤ c) (hlo : y ≤ 1 + a + 2*c) (hhi : a + c ≤ (y-1/2)/2) :
    0 ≤ L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2 := by
  have key : ∀ c0, 0 ≤ (c - c0)*(-L*(1-a)+2*a+4*L*(L-1)^2*c0) →
      0 ≤ L/2 - 2*L*a*(1-a) - L*(1-a)*c0 + a*(1+a+2*c0-y) + 2*L*(L-1)^2*c0^2 →
      0 ≤ L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2 := by
    intro c0 h h'
    have : 0 ≤ 2*L*(L-1)^2*(c-c0)^2 := by positivity
    nlinarith
  by_cases hH : -L*(1-a)+2*a+4*L*(L-1)^2*((y-1/2)/2-a) ≤ 0
  · exact key ((y-1/2)/2-a) (mul_nonneg_of_nonpos_of_nonpos (by linarith) hH)
      (alg_hi L a _ y h1 (by linarith) hy1 hy2 (by linarith) (by ring))
  push Not at hH
  obtain ⟨l, hl0, hl1, hlc, hG⟩ : ∃ l, 0 ≤ l ∧ y ≤ 1+a+2*l ∧ l ≤ c ∧ 0 ≤ L/2 - 2*L*a*(1-a) - L*(1-a)*l + a*(1+a+2*l-y) + 2*L*(L-1)^2*l^2 := by
    rcases le_total (y-1) a with h | h
    · exact ⟨0, le_rfl, by linarith, hc, alg_zero L a y h1 hy1 hy2 h⟩
    · exact ⟨(y-1-a)/2, by linarith, by linarith, by linarith, alg_lo L a _ y h1 hy1 hy2 (by ring)⟩
  by_cases hB : 0 ≤ -L*(1-a)+2*a+4*L*(L-1)^2*l
  · exact key l (mul_nonneg (by linarith) hB) hG
  push Not at hB
  have hp : 0 < (L-1)^2 := by
    rcases (sq_nonneg (L-1)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hH hB; linarith
  have hp' : 0 < 4*L*(L-1)^2 := by positivity
  have hw : 4*L*(L-1)^2*((L*(1-a)-2*a)/(4*L*(L-1)^2)) = L*(1-a)-2*a := mul_div_cancel₀ _ hp'.ne'
  have b1 : l ≤ (L*(1-a)-2*a)/(4*L*(L-1)^2) := by rw [le_div_iff₀ hp']; linarith
  have b2 : (L*(1-a)-2*a)/(4*L*(L-1)^2) ≤ (y-1/2)/2-a := by rw [div_le_iff₀ hp']; linarith
  refine key _ ?_ (alg_crit L a _ y h1 h2 hy1 hy2 (by linarith) (by linarith) (by linarith) hw.symm)
  rw [hw]
  simp

lemma cubic_bounds (y : ℝ) (hy1 : 1.46387722696 < y) (hy2 : y < 1.46387722697) :
  let A := -8*(2*y - 3); let B := -4*y^2 + 40*y - 53; let C := 2*(4*y^2 - 15*y + 16); let E := -4*(y^2 - 3*y + 3)
  0.03685 < B^2-3*A*C ∧ (4*A*B*C-9*A^2*E-B^3) < 0.03235 := by
  intro A B C E
  have y0 : 0 ≤ y := by linarith
  have l2 := pow_lt_pow_left₀ hy1 (by norm_num) (n := 2) (by norm_num)
  have l3 := pow_lt_pow_left₀ hy1 (by norm_num) (n := 3) (by norm_num)
  have l4 := pow_lt_pow_left₀ hy1 (by norm_num) (n := 4) (by norm_num)
  have l5 := pow_lt_pow_left₀ hy1 (by norm_num) (n := 5) (by norm_num)
  have l6 := pow_lt_pow_left₀ hy1 (by norm_num) (n := 6) (by norm_num)
  have u2 := pow_lt_pow_left₀ hy2 y0 (n := 2) (by norm_num)
  have u3 := pow_lt_pow_left₀ hy2 y0 (n := 3) (by norm_num)
  have u4 := pow_lt_pow_left₀ hy2 y0 (n := 4) (by norm_num)
  have u5 := pow_lt_pow_left₀ hy2 y0 (n := 5) (by norm_num)
  have u6 := pow_lt_pow_left₀ hy2 y0 (n := 6) (by norm_num)
  norm_num at l2 l3 l4 l5 l6 u2 u3 u4 u5 u6
  constructor
  · simp only [A, B, C]; ring_nf; linarith
  · simp only [A, B, C, E]; ring_nf; linarith

lemma cubic_nonneg (L y : ℝ) (h1 : 152/100 ≤ L) (hy : coefficient y) :
    0 ≤ 4*(L-1)^2*((6-4*y)*L-(y-1)^2)-L^2+2*y*L+4*(y-2) := by
  obtain ⟨hy1, hy2, hP⟩ := hy
  obtain ⟨hh, hN⟩ := cubic_bounds y hy1 hy2
  obtain ⟨R, hR⟩ : ∃ R, R = 4*(L-1)^2*((6-4*y)*L-(y-1)^2)-L^2+2*y*L+4*(y-2) := ⟨_, rfl⟩
  rw [← hR]
  obtain ⟨A, hA⟩ : ∃ A, A = -8*(2*y - 3) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = -4*y^2 + 40*y - 53 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 2*(4*y^2 - 15*y + 16) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = -4*(y^2 - 3*y + 3) := ⟨_, rfl⟩
  rw [← hA, ← hB, ← hC] at hh
  rw [← hA, ← hB, ← hC, ← hE] at hN
  have hA' : 0.5779 < A := by rw [hA]; linarith
  have e : 4*(B^2-3*A*C)^3*R = (2*(B^2-3*A*C)*L-(9*A*E-B*C))^2*(A*(B^2-3*A*C)*L-(4*A*B*C-9*A^2*E-B^3)) := by
    rw [hR, hA, hB, hC, hE]
    linear_combination (9216*L*y^5 + 23040*L*y^4 - 50688*L*y^3 - 320256*L*y^2 + 760896*L*y - 436320*L + 256*y^6 - 7680*y^5 - 23616*y^4 + 204032*y^3 - 423504*y^2 + 393504*y - 150988) * hP
  have h3 : 0 ≤ A*(B^2-3*A*C)*L-(4*A*B*C-9*A^2*E-B^3) := by
    have t1 : 0.5779*0.03685 ≤ A*(B^2-3*A*C) := mul_le_mul hA'.le hh.le (by norm_num) (by linarith)
    have t2 : 0.5779*0.03685*(152/100) ≤ A*(B^2-3*A*C)*L := mul_le_mul t1 h1 (by norm_num) (le_trans (by norm_num) t1)
    have t3 : (0.03235:ℝ) ≤ 0.5779*0.03685*(152/100) := by norm_num
    linarith
  have hp : 0 < B^2-3*A*C := by linarith
  have h4 : 0 ≤ 4*(B^2-3*A*C)^3*R := by rw [e]; positivity
  exact nonneg_of_mul_nonneg_right h4 (by positivity)

lemma alg_big (L a c y : ℝ) (h1 : 152/100 ≤ L) (hy : coefficient y) :
    0 ≤ L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2 := by
  have hR0 := cubic_nonneg L y h1 hy
  obtain ⟨R, hR⟩ : ∃ R, R = 4*(L-1)^2*((6-4*y)*L-(y-1)^2)-L^2+2*y*L+4*(y-2) := ⟨_, rfl⟩
  rw [← hR] at hR0
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 = (6-4*y)*L - (y-1)^2 := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k1, k1 = -4*L*(2*L+1) + 2*(L+2)*(2*L-1+y) := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k2, k2 = 8*L*(2*L+1)*(L-1)^2 - (L+2)^2 := ⟨_, rfl⟩
  have e : 4*(2*L+1)*(L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2) =
     (2*(2*L+1)*a - (2*L-1+y-(L+2)*c))^2 + (k0 + k1*c + k2*c^2) := by rw [hk0, hk1, hk2]; ring
  have e2 : 4*k0*k2 - k1^2 = 8*L*(2*L+1)*R := by rw [hk0, hk1, hk2, hR]; ring
  have p2 : 0 < k2 := by
    obtain ⟨t, ht⟩ : ∃ t, t = L - 152/100 := ⟨_, rfl⟩
    have hL : L = t + 152/100 := by linarith
    have ht0 : 0 ≤ t := by linarith
    rw [hk2, hL]
    have : 0 ≤ t^2 := by positivity
    have : 0 ≤ t^3 := by positivity
    have : 0 ≤ t^4 := by positivity
    nlinarith
  have p3 : 0 ≤ 4*k0*k2 - k1^2 := by rw [e2]; positivity
  have p4 : 0 ≤ k0 + k1*c + k2*c^2 := by
    have : 0 ≤ 4*k2*(k0 + k1*c + k2*c^2) := by nlinarith [sq_nonneg (2*k2*c+k1)]
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have : 0 ≤ 4*(2*L+1)*(L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2) := by
    rw [e]; positivity
  exact nonneg_of_mul_nonneg_right this (by linarith)

lemma alg_all (L a c y : ℝ) (h1 : 1 ≤ L) (hy : coefficient y) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hlo : y ≤ 1 + a + 2*c) (hhi : a + c ≤ (y-1/2)/2) :
    0 ≤ L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2 := by
  have hy1 := hy.1
  have hy2 := hy.2.1
  rcases le_total L (1495/1000) with h | h
  · exact alg_small L a c y h1 h hy1 hy2 hc hlo hhi
  rcases le_total L (152/100) with h' | h'
  · exact alg_mid L a c y h h' hy1 hy2 hc (by linarith)
  · exact alg_big L a c y h' hy

lemma scalar (a c y D s : ℝ) (hy : coefficient y) (ha : 0 < a) (hc : 0 < c) (hs : 0 ≤ s)
    (hD : D = y - 2*a - 2*c) (hD2 : 1/2 ≤ D) (hM : D ≤ 1 - a) :
    a*D + (1-a)*(a+c) + (s/(c+s)*(a*(1-a-D)) - 2*s^2) ≤ 1/2 := by
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + s/c := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL]
    have : 0 ≤ s/c := by positivity
    linarith
  have hsL : s = (L-1)*c := by rw [hL]; field_simp; ring
  have hL0 : 0 < L := by linarith
  have key := alg_all L a c y hL1 hy hc.le ha.le (by linarith) (by linarith)
  have hf : s/(c+s) = (L-1)/L := by
    rw [div_eq_div_iff (by positivity) hL0.ne', hsL]; ring
  have e : 1/2 - (a*D + (1-a)*(a+c) + (s/(c+s)*(a*(1-a-D)) - 2*s^2)) =
     (L/2 - 2*L*a*(1-a) - L*(1-a)*c + a*(1+a+2*c-y) + 2*L*(L-1)^2*c^2)/L := by
    rw [hf, hsL, hD]; field_simp; ring
  have := div_nonneg key hL0.le
  linarith

end Prove2MeButterflyCut.Proof_sharp_cut_bound

open Prove2MeButterflyCut.Proof_sharp_cut_bound

theorem Prove2MeButterflyCut.sharp_cut_bound {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (ha : A.Nonempty) (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (D y : ℝ) (hy : coefficient y)
    (hD : D = (∑ x ∈ A, deg G x) / A.card) (hlarge : 1 / 2 ≤ D)
    (hcut : ∀ x ∉ A, ∀ z ∉ A, G.Adj x z → deg G x + deg G z ≤ y - D) :
    4 * G.edgeFinset.card ≤ n ^ 2 := by
  have hn : 0 < n := by
    obtain ⟨x, _⟩ := ha
    exact x.pos
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = n := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast hn
  have hAc : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have htot : 2 * (G.edgeFinset.card : ℝ) = N * ∑ v, deg G v := by
    have h := G.sum_degrees_eq_twice_card_edges
    have h' : (∑ v, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast h
    rw [← h', Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold deg
    rw [← hNdef, mul_div_cancel₀ _ hN.ne']
    congr 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w; simp
  have hsplit : ∑ v, deg G v = ∑ v ∈ A, deg G v + ∑ v ∈ Aᶜ, deg G v :=
    (Finset.sum_add_sum_compl A _).symm
  have hAD : ∑ v ∈ A, deg G v = A.card * D := by rw [hD, mul_div_cancel₀ _ hAc.ne']
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = A.card / N := ⟨_, rfl⟩
  have haN : (A.card : ℝ) = a * N := by rw [hadef, div_mul_cancel₀ _ hN.ne']
  have ha0 : 0 < a := by rw [hadef]; exact div_pos hAc hN
  have hBc : ((Aᶜ).card : ℝ) = (1 - a) * N := by
    have := Finset.card_add_card_compl A
    have h2 : (A.card : ℝ) + (Aᶜ).card = N := by
      rw [hNdef]; exact_mod_cast (by simpa using this)
    linarith
  obtain ⟨dA, hdA⟩ : ∃ f : Fin n → ℝ, f = fun v => ((A.filter (G.Adj v)).card : ℝ) / N := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ f : Fin n → ℝ, f = fun v => ((Aᶜ.filter (G.Adj v)).card : ℝ) / N := ⟨_, rfl⟩
  have hdeg : ∀ v, deg G v = dA v + q v := by
    intro v
    rw [hdA, hqd]
    unfold deg
    simp only
    rw [← hNdef, ← add_div]
    congr 1
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter disjoint_compl_right), ← Finset.filter_union,
      Finset.union_compl]
  have hdAle : ∀ v, dA v ≤ a := by
    intro v
    rw [hdA, hadef]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hN.le
  have hdouble : ∑ v ∈ Aᶜ, dA v = ∑ v ∈ A, deg G v := by
    have h1 : ∑ v ∈ A, deg G v = ∑ v ∈ A, q v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hdeg v, hdA]
      have : A.filter (G.Adj v) = ∅ := Finset.filter_eq_empty_iff.2 fun w hw => hi v hv w hw
      simp [this]
    rw [h1, hdA, hqd]
    simp only [Finset.card_filter, Nat.cast_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp only [G.adj_comm]
  have hsumm : ∑ v ∈ Aᶜ, (a - dA v) = N * (a * (1 - a - D)) := by
    rw [Finset.sum_sub_distrib, hdouble, hAD, Finset.sum_const, nsmul_eq_mul, hBc, haN]; ring
  have hm0 : ∀ v ∈ Aᶜ, 0 ≤ a - dA v := fun v _ => by linarith [hdAle v]
  have hM : D ≤ 1 - a := by
    have h := Finset.sum_nonneg hm0
    rw [hsumm] at h
    have := nonneg_of_mul_nonneg_right h hN
    have := nonneg_of_mul_nonneg_right this ha0
    linarith
  have hadj : ∀ v w, G.Adj v w → G.Adj w v := fun v w h => h.symm
  have hcut' : ∀ v ∈ Aᶜ, ∀ w ∈ Aᶜ, G.Adj v w → deg G v + deg G w ≤ y - D := fun v hv w hw h =>
    hcut v (Finset.mem_compl.1 hv) w (Finset.mem_compl.1 hw) h
  have hzs : ∀ e : ℝ, ∑ v ∈ Aᶜ, (deg G v - e) = ∑ v ∈ Aᶜ, deg G v - (1 - a) * N * e := by
    intro e
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hBc]
  have fin : ∑ v, deg G v ≤ N * (1/2) → 4 * G.edgeFinset.card ≤ n ^ 2 := by
    intro h
    have h1 := mul_le_mul_of_nonneg_left h hN.le
    rw [← htot] at h1
    have : (4 * G.edgeFinset.card : ℝ) ≤ (n:ℝ) ^ 2 := by rw [← hNdef]; linarith
    exact_mod_cast this
  apply fin
  rw [hsplit, hAD, haN]
  obtain ⟨c, hcdef⟩ : ∃ c, c = (y - D)/2 - a := ⟨_, rfl⟩
  rcases le_or_gt c 0 with hc | hc
  · have := cost_nonpos Aᶜ G.Adj hadj N hN q (fun v => a - dA v) (fun v => deg G v - a)
      (fun v _ => by rw [hqd]) (fun v _ => by rw [hdeg v]; ring) hm0
      (fun v hv w hw h => by have := hcut' v hv w hw h; linarith)
    rw [hzs, hsumm] at this
    have h2 : 0 ≤ N * (1 - 2*a)^2 := by positivity
    nlinarith
  · obtain ⟨s, hs0, hs, hs'⟩ : ∃ s : ℝ, 0 ≤ s ∧ (∀ v ∈ Aᶜ, deg G v - (a + c) ≤ s) ∧ (s = 0 ∨ ∃ v ∈ Aᶜ, deg G v - (a + c) = s) := by
      rcases (Aᶜ).eq_empty_or_nonempty with h | h
      · exact ⟨0, le_rfl, by simp [h], Or.inl rfl⟩
      · obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image Aᶜ (fun v => deg G v - (a + c)) h
        rcases le_total (deg G v - (a+c)) 0 with h0 | h0
        · exact ⟨0, le_rfl, fun w hw => (hmax w hw).trans h0, Or.inl rfl⟩
        · exact ⟨_, h0, hmax, Or.inr ⟨v, hv, rfl⟩⟩
    have := cost_pos Aᶜ G.Adj hadj N hN q (fun v => a - dA v) (fun v => deg G v - (a + c)) c s hc hs0
      (fun v _ => by rw [hqd]) (fun v _ => by rw [hdeg v]; ring) hm0
      (fun v hv w hw h => by have := hcut' v hv w hw h; linarith) hs hs'
    rw [hzs, hsumm] at this
    have h2 := mul_le_mul_of_nonneg_left (scalar a c y D s hy ha0 hc hs0 (by linarith) hlarge hM) hN.le
    linarith
