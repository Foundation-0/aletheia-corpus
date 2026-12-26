-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeDArcaisDistinctZeros.Proof_positive_density_scale.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeDArcaisDistinctZeros

open Prove2MeDArcaisDistinctZeros

open scoped BigOperators

namespace Prove2MeDArcaisDistinctZeros.Proof_positive_density_scale

noncomputable def du (n : ℕ) : ℝ := ∑ d ∈ n.divisors, ((d:ℝ))⁻¹

lemma du_nonneg (n : ℕ) : 0 ≤ du n := Finset.sum_nonneg (fun _ _ => by positivity)

lemma du_zero : du 0 = 0 := by simp [du]

lemma du_ge_one (n : ℕ) (hn : 0 < n) : 1 ≤ du n := by
  have h := Finset.single_le_sum (f := fun d : ℕ => ((d:ℝ))⁻¹) (s := n.divisors)
    (fun _ _ => by positivity) (Nat.one_mem_divisors.2 hn.ne')
  simpa [du] using h

lemma exists_Z : ∃ Z : ℝ, 1 ≤ Z ∧ ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z := by
  have hs : Summable (fun d : ℕ => ((d:ℝ) * √(d:ℝ))⁻¹) := by
    have := (Real.summable_one_div_nat_rpow (p := 3/2)).2 (by norm_num)
    refine this.congr (fun d => ?_)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · norm_num
    · have hd' : (0:ℝ) < d := by exact_mod_cast hd
      rw [Real.sqrt_eq_rpow, one_div]
      congr 1
      conv_rhs => rw [← Real.rpow_one_add' hd'.le (by norm_num)]
      norm_num
  refine ⟨1 + ∑' d : ℕ, ((d:ℝ) * √(d:ℝ))⁻¹, ?_, fun s => ?_⟩
  · have : 0 ≤ ∑' d : ℕ, ((d:ℝ) * √(d:ℝ))⁻¹ := tsum_nonneg (fun _ => by positivity)
    linarith
  · have := hs.sum_le_tsum s (fun _ _ => by positivity)
    linarith

lemma swap_bound (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (N : ℕ) :
    ∑ m ∈ Finset.Ioc 0 N, ∑ d ∈ m.divisors, f d
      ≤ N * ∑ d ∈ Finset.Ioc 0 N, f d * (d:ℝ)⁻¹ := by
  have h1 : ∀ m ∈ Finset.Ioc 0 N, ∑ d ∈ m.divisors, f d
      = ∑ d ∈ Finset.Ioc 0 N, if d ∣ m then f d else 0 := by
    intro m hm
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc] at *
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hm.1, (Nat.le_of_dvd hm.1 h).trans hm.2⟩, h⟩
    · rintro ⟨h, h'⟩
      exact ⟨h', by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
  have h2 : ((N / d : ℕ) : ℝ) ≤ (N:ℝ) / d := Nat.cast_div_le
  calc ((N / d : ℕ) : ℝ) * f d ≤ ((N:ℝ) / d) * f d := mul_le_mul_of_nonneg_right h2 (hf d)
    _ = _ := by ring

lemma sum_du (Z : ℝ) (hZ : ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z) (N : ℕ) :
    ∑ m ∈ Finset.Ioc 0 N, du m ≤ Z * N := by
  refine (swap_bound (fun d => (d:ℝ)⁻¹) (fun d => by positivity) N).trans ?_
  rw [mul_comm Z]
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum ?_) (hZ (Finset.Ioc 0 N))) (by positivity)
  intro d hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (Finset.mem_Ioc.1 hd).1
  have h0 : 0 < √(d:ℝ) := Real.sqrt_pos.2 (by linarith)
  rw [← mul_inv]
  apply inv_anti₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.sqrt_le_left (by linarith) |>.2 (by nlinarith)

lemma sum_du_sq (Z : ℝ) (hZ1 : 1 ≤ Z) (hZ : ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z) (N : ℕ) :
    ∑ m ∈ Finset.Ioc 0 N, du m ^ 2 ≤ Z ^ 2 * N := by
  have h1 : ∀ m ∈ Finset.Ioc 0 N, du m ^ 2 ≤ Z * ∑ d ∈ m.divisors, (√(d:ℝ))⁻¹ := by
    intro m hm
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul m.divisors
      (r := fun d : ℕ => (d:ℝ)⁻¹) (f := fun d : ℕ => ((d:ℝ) * √(d:ℝ))⁻¹) (g := fun d : ℕ => (√(d:ℝ))⁻¹)
      (fun _ _ => by positivity) (fun _ _ => by positivity) (fun d _ => by
        have : √(d:ℝ) * √(d:ℝ) = d := Real.mul_self_sqrt (by positivity)
        rw [← mul_inv, mul_assoc, this, ← sq, inv_pow])
    refine h.trans (mul_le_mul_of_nonneg_right (hZ _) (Finset.sum_nonneg (fun _ _ => by positivity)))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 := swap_bound (fun d => (√(d:ℝ))⁻¹) (fun d => by positivity) N
  have h3 : ∑ d ∈ Finset.Ioc 0 N, (√(d:ℝ))⁻¹ * (d:ℝ)⁻¹ ≤ Z := by
    refine le_trans (le_of_eq ?_) (hZ (Finset.Ioc 0 N))
    exact Finset.sum_congr rfl (fun d _ => by rw [← mul_inv, mul_comm])
  calc _ ≤ Z * (N * Z) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = _ := by ring

lemma range_le_Ioc (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (h0 : f 0 = 0) (n : ℕ) :
    ∑ m ∈ Finset.range n, f m ≤ ∑ m ∈ Finset.Ioc 0 n, f m := by
  have : ∑ m ∈ Finset.range (n+1), f m = ∑ m ∈ Finset.Ioc 0 n, f m := by
    symm
    apply Finset.sum_subset
    · intro x hx; simp at *; omega
    · intro x hx hx'
      have : x = 0 := by simp at *; omega
      rw [this, h0]
  rw [← this, Finset.sum_range_succ]
  linarith [hf n]

lemma range_refl_Ioc (f : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, f (n - m) = ∑ m ∈ Finset.Ioc 0 n, f m := by
  refine Finset.sum_nbij' (fun m => n - m) (fun m => n - m) ?_ ?_ ?_ ?_ ?_
  all_goals intro a ha
  all_goals simp at *
  all_goals omega

lemma conv_du (Z : ℝ) (hZ1 : 1 ≤ Z) (hZ : ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z) (n : ℕ) :
    ∑ m ∈ Finset.range n, du (n - m) * du m ≤ Z ^ 2 * n := by
  have h1 := sum_du_sq Z hZ1 hZ n
  have h2 := range_le_Ioc (fun m => du m ^ 2) (fun _ => by positivity) (by simp [du_zero]) n
  have h3 := range_refl_Ioc (fun m => du m ^ 2) n
  have h4 : ∑ m ∈ Finset.range n, du (n - m) * du m
      ≤ ∑ m ∈ Finset.range n, (du (n-m) ^ 2 / 2 + du m ^ 2 / 2) :=
    Finset.sum_le_sum (fun m _ => by nlinarith [sq_nonneg (du (n-m) - du m)])
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at h4
  linarith

noncomputable def dA : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => (∑ m ∈ Finset.range n, ((n-m:ℕ):ℝ) * du (n-m) * dA k m) / n

lemma dA_nonneg (k : ℕ) : ∀ n, 0 ≤ dA k n := by
  induction k with
  | zero => intro n; rw [dA]; split_ifs <;> norm_num
  | succ k ih =>
    intro n
    rw [dA]
    exact div_nonneg (Finset.sum_nonneg (fun m _ => mul_nonneg (mul_nonneg (by positivity) (du_nonneg _)) (ih m))) (by positivity)

lemma cast_du (n : ℕ) (hn : 0 < n) : (n:ℝ) * du n = ∑ d ∈ n.divisors, (d:ℝ) := by
  have h := Nat.sum_div_divisors n (fun d => (d:ℝ))
  rw [← h, du, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Nat.dvd_of_mem_divisors hd
  have : (d:ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    positivity
  rw [Nat.cast_div hd' this, div_eq_mul_inv]

lemma value_zero (x : ℂ) : value x 0 = 1 := by
  rw [value, Nat.strongRecOn_eq]; simp

lemma value_rec (x : ℂ) (n : ℕ) (hn : 0 < n) :
    value x n = x / n * ∑ m ∈ Finset.range n, value x m * (((n-m:ℕ):ℝ) * du (n-m) : ℝ) := by
  have h1 : value x n = x / n * ∑ k : Fin n, value x (n-1-k.val) * (∑ d ∈ (k.val+1).divisors, (d : ℂ)) := by
    conv_lhs => rw [value, Nat.strongRecOn_eq]
    rw [dif_neg hn.ne']
    rfl
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => value x (n-1-k) * (∑ d ∈ (k+1).divisors, (d : ℂ))) n,
    ← Finset.sum_range_reflect]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := Finset.mem_range.1 hm
  rw [show n - 1 - (n - 1 - m) = m by omega, show n - 1 - m + 1 = n - m by omega,
    cast_du _ (by omega)]
  push_cast
  rfl

lemma value_eq (x : ℂ) (n : ℕ) : ∀ N, n ≤ N → value x n = ∑ k ∈ Finset.range (N+1), (dA k n : ℂ) * x^k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [value_zero, Finset.sum_range_succ', Finset.sum_eq_zero]
      · simp [dA]
      · intro k _
        simp [dA]
    · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N-1, by omega⟩
      rw [value_rec x n hn, Finset.sum_range_succ']
      have h0 : dA 0 n = 0 := by simp [dA, hn.ne']
      rw [h0]
      have h1 : ∀ m ∈ Finset.range n, value x m * (((n-m:ℕ):ℝ) * du (n-m) : ℝ)
          = ∑ k ∈ Finset.range (N+1), (dA k m : ℂ) * x^k * (((n-m:ℕ):ℝ) * du (n-m) : ℝ) := by
        intro m hm
        have hm' := Finset.mem_range.1 hm
        rw [ih m hm' N (by omega), Finset.sum_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [dA]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m _
      ring

noncomputable def dp (x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n+1), dA k n * x^k

lemma dp_value (x : ℝ) (n : ℕ) : value (x:ℂ) n = (dp x n : ℂ) := by
  rw [value_eq x n n le_rfl, dp]; push_cast; rfl

lemma dp_zero (x : ℝ) : dp x 0 = 1 := by simp [dp, dA]

lemma dp_nonneg (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ dp x n :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (dA_nonneg _ _) (by positivity))

lemma dp_rec (x : ℝ) (n : ℕ) (hn : 0 < n) :
    n * dp x n = x * ∑ m ∈ Finset.range n, ((n-m:ℕ):ℝ) * du (n-m) * dp x m := by
  have h := value_rec (x:ℂ) n hn
  simp only [dp_value] at h
  have h' : dp x n = x / n * ∑ m ∈ Finset.range n, dp x m * (((n-m:ℕ):ℝ) * du (n-m)) := by
    exact_mod_cast h
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [h', div_mul_eq_mul_div, mul_div_cancel₀ _ hn']
  congr 1
  exact Finset.sum_congr rfl (fun m _ => by ring)

lemma dp_le (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    dp x n ≤ x * ∑ m ∈ Finset.range n, du (n-m) * dp x m := by
  have h := dp_rec x n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ m ∈ Finset.range n, ((n-m:ℕ):ℝ) * du (n-m) * dp x m
      ≤ n * ∑ m ∈ Finset.range n, du (n-m) * dp x m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (du_nonneg _) (dp_nonneg x hx _))
    exact_mod_cast Nat.sub_le n m
  have h2 := mul_le_mul_of_nonneg_left h1 hx
  rw [← h] at h2
  refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) hn'
  ring

lemma shift_le (h : ℕ → ℝ) (hh : ∀ k, 0 ≤ h k) (j n : ℕ) :
    ∑ m ∈ Finset.range n, (if j < m then h (m-j) else 0) ≤ ∑ k ∈ Finset.range (n-j), h k := by
  rw [← Finset.sum_filter]
  have h1 : ∑ m ∈ (Finset.range n).filter (fun m => j < m), h (m-j)
      = ∑ k ∈ ((Finset.range n).filter (fun m => j < m)).image (fun m => m - j), h k := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    simp at ha hb hab
    omega
  rw [h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp at hk ⊢
    obtain ⟨a, ha, rfl⟩ := hk
    omega
  · intros; exact hh _

lemma dp_le2 (Z : ℝ) (hZ1 : 1 ≤ Z) (hZ : ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z)
    (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    dp x n ≤ x * du n + x^2 * (Z^2*n) * ∑ m ∈ Finset.range n, dp x m := by
  have h1 : ∀ m ∈ Finset.range n, du (n-m) * dp x m ≤ (if m = 0 then du n else 0)
      + x * ∑ j ∈ Finset.range n, (if j < m then du (n-m) * du (m-j) * dp x j else 0) := by
    intro m hm
    have hm' := Finset.mem_range.1 hm
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp [dp_zero]
    · rw [if_neg h0.ne', zero_add]
      have h2 := mul_le_mul_of_nonneg_left (dp_le x hx m h0) (du_nonneg (n-m))
      refine h2.trans (le_of_eq ?_)
      rw [← Finset.sum_filter]
      have : (Finset.range n).filter (fun j => j < m) = Finset.range m := by
        ext j; simp; omega
      rw [this, mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by ring)
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' , if_pos (Finset.mem_range.2 hn), ← Finset.mul_sum, Finset.sum_comm] at h2
  have h3 : ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range n, (if j < m then du (n-m) * du (m-j) * dp x j else 0)
      ≤ ∑ j ∈ Finset.range n, (Z^2*n) * dp x j := by
    apply Finset.sum_le_sum
    intro j hj
    have h4 : ∑ m ∈ Finset.range n, (if j < m then du (n-m) * du (m-j) * dp x j else 0)
        = (∑ m ∈ Finset.range n, (if j < m then du ((n-j) - (m-j)) * du (m-j) else 0)) * dp x j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs with h
      · rw [show n - j - (m - j) = n - m by omega]
      · simp
    rw [h4]
    apply mul_le_mul_of_nonneg_right _ (dp_nonneg x hx j)
    refine (shift_le (fun k => du ((n-j) - k) * du k) (fun k => mul_nonneg (du_nonneg _) (du_nonneg _)) j n).trans ?_
    refine (conv_du Z hZ1 hZ (n-j)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast Nat.sub_le n j
  rw [← Finset.mul_sum] at h3
  have h5 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left h3 hx) _)) hx
  refine (dp_le x hx n hn).trans (h5.trans (le_of_eq ?_))
  ring

lemma gf_deriv (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    ∑ m ∈ Finset.range (N+1), dp x m * (m * q^(m-1)) ≤
      x * (∑ k ∈ Finset.range (N+1), du k * (k * q^(k-1))) * ∑ m ∈ Finset.range (N+1), dp x m * q^m := by
  have h1 : ∀ m ∈ Finset.range (N+1), dp x m * (m * q^(m-1)) =
      ∑ j ∈ Finset.range (N+1), (if j < m then x * (dp x j * q^j) * (du (m-j) * ((m-j:ℕ) * q^(m-j-1))) else 0) := by
    intro m hm
    have hm' := Finset.mem_range.1 hm
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp
    · rw [← Finset.sum_filter]
      have : (Finset.range (N+1)).filter (fun j => j < m) = Finset.range m := by
        ext j; simp; omega
      rw [this, show dp x m * (m * q^(m-1)) = (m * dp x m) * q^(m-1) by ring, dp_rec x m h0,
        Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.1 hj
      rw [show m - 1 = j + (m - j - 1) by omega, pow_add]
      ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have h2 : ∑ m ∈ Finset.range (N+1), (if j < m then x * (dp x j * q^j) * (du (m-j) * ((m-j:ℕ) * q^(m-j-1))) else 0)
      = x * (dp x j * q^j) * ∑ m ∈ Finset.range (N+1), (if j < m then (du (m-j) * ((m-j:ℕ) * q^(m-j-1))) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp
  have hpos : ∀ k : ℕ, 0 ≤ du k * ((k:ℝ) * q^(k-1)) := fun k => mul_nonneg (du_nonneg _) (by positivity)
  have h3 := shift_le (fun k => du k * ((k:ℝ) * q^(k-1))) hpos j (N+1)
  have h4 : ∑ k ∈ Finset.range (N+1-j), du k * ((k:ℝ) * q^(k-1)) ≤ ∑ k ∈ Finset.range (N+1), du k * ((k:ℝ) * q^(k-1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk; simp at hk ⊢; omega
    · intros; exact hpos _
  rw [h2]
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (mul_nonneg hx (mul_nonneg (dp_nonneg x hx j) (pow_nonneg hq j)))
  refine h5.trans (le_of_eq ?_)
  ring

lemma gf_bound (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    ∑ m ∈ Finset.range (N+1), dp x m * q^m ≤ Real.exp (x * ∑ k ∈ Finset.range (N+1), du k * q^k) := by
  have hd : ∀ f : ℕ → ℝ, ∀ t : ℝ, HasDerivAt (fun t : ℝ => ∑ m ∈ Finset.range (N+1), f m * t^m)
      (∑ m ∈ Finset.range (N+1), f m * (m * t^(m-1))) t := by
    intro f t
    apply HasDerivAt.fun_sum
    intro m _
    exact (hasDerivAt_pow m t).const_mul (f m)
  have hH : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (∑ m ∈ Finset.range (N+1), dp x m * t^m) * Real.exp (-(x * ∑ k ∈ Finset.range (N+1), du k * t^k)))
      ((∑ m ∈ Finset.range (N+1), dp x m * (m * t^(m-1))) * Real.exp (-(x * ∑ k ∈ Finset.range (N+1), du k * t^k))
        + (∑ m ∈ Finset.range (N+1), dp x m * t^m) * (Real.exp (-(x * ∑ k ∈ Finset.range (N+1), du k * t^k)) * (-(x * ∑ k ∈ Finset.range (N+1), du k * (k * t^(k-1)))))) t := by
    intro t
    exact (hd (dp x) t).mul (((hd du t).const_mul x).neg.exp)
  have hanti : AntitoneOn (fun t : ℝ => (∑ m ∈ Finset.range (N+1), dp x m * t^m) * Real.exp (-(x * ∑ k ∈ Finset.range (N+1), du k * t^k))) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t _ => (hH t).continuousAt.continuousWithinAt
    · exact fun t _ => (hH t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hH t).deriv]
      have h1 := gf_deriv x hx N t (le_of_lt ht)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(x * ∑ k ∈ Finset.range (N+1), du k * t^k))).le
      linarith
  have h := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq) hq
  have e1 : ∑ m ∈ Finset.range (N+1), dp x m * (0:ℝ)^m = 1 := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero] <;> simp [dp_zero]
  have e2 : ∑ m ∈ Finset.range (N+1), du m * (0:ℝ)^m = 0 := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero] <;> simp [du_zero]
  simp only [e1, e2, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
  exact h

lemma G_bound (Z : ℝ) (hZ0 : 1 ≤ Z) (hZ : ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N+1), du k * q^k ≤ Z * (q / (1-q)) := by
  have h1 : ∀ N : ℕ, (Z * N - ∑ k ∈ Finset.range (N+1), du k) * q^N ≤
      Z * (∑ k ∈ Finset.range N, q^(k+1)) - ∑ k ∈ Finset.range (N+1), du k * q^k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ (fun k => du k) (N+1), Finset.sum_range_succ (fun k => du k * q^k) (N+1),
        Finset.sum_range_succ (fun k => q^(k+1)) N]
      have h2 : 0 ≤ Z * N - ∑ k ∈ Finset.range (N+1), du k := by
        have := sum_du Z hZ N
        have h3 : ∑ k ∈ Finset.range (N+1), du k = ∑ k ∈ Finset.Ioc 0 N, du k := by
          symm
          apply Finset.sum_subset
          · intro x hx; simp at *; omega
          · intro x hx hx'
            have : x = 0 := by simp at *; omega
            rw [this, du_zero]
        linarith
      have h4 : q^(N+1) ≤ q^N := pow_le_pow_of_le_one hq hq1.le (Nat.le_succ N)
      have h5 := mul_le_mul_of_nonneg_left h4 h2
      push_cast
      nlinarith
  have h2 : 0 ≤ Z * N - ∑ k ∈ Finset.range (N+1), du k := by
    have := sum_du Z hZ N
    have h3 : ∑ k ∈ Finset.range (N+1), du k = ∑ k ∈ Finset.Ioc 0 N, du k := by
      symm
      apply Finset.sum_subset
      · intro x hx; simp at *; omega
      · intro x hx hx'
        have : x = 0 := by simp at *; omega
        rw [this, du_zero]
    linarith
  have h3 := (mul_nonneg h2 (pow_nonneg hq N)).trans (h1 N)
  have h4 : ∑ k ∈ Finset.range N, q^(k+1) ≤ q / (1-q) := by
    rw [le_div_iff₀ (by linarith)]
    have h5 := geom_sum_mul_neg q N
    simp only [pow_succ', ← Finset.mul_sum]
    rw [mul_assoc, h5]
    nlinarith [pow_nonneg hq N]
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ Z)
  linarith

lemma sum_dp_bound (Z : ℝ) (hZ0 : 1 ≤ Z) (hZ : ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z)
    (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 < s) :
    ∑ m ∈ Finset.range n, dp (s^2/n) m ≤ Real.exp ((Z+1)*s) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx : 0 ≤ s^2/n := by positivity
  set q : ℝ := n / (n+s) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have h1 := gf_bound (s^2/n) hx n q hq0.le
  have h2 := G_bound Z hZ0 hZ q hq0.le hq1 n
  have h3 : s^2/n * (Z * (q/(1-q))) = Z * s := by
    have : 1 - q = s/(n+s) := by rw [hq]; field_simp; ring
    rw [this, hq]; field_simp
  have h4 : ∑ m ∈ Finset.range (n+1), dp (s^2/n) m * q^m ≤ Real.exp (Z*s) := by
    refine h1.trans (Real.exp_le_exp.2 ?_)
    rw [← h3]
    exact mul_le_mul_of_nonneg_left h2 hx
  have h5 : q^n * ∑ m ∈ Finset.range n, dp (s^2/n) m ≤ Real.exp (Z*s) := by
    refine le_trans ?_ h4
    rw [Finset.sum_range_succ, Finset.mul_sum]
    have h6 : ∑ m ∈ Finset.range n, q^n * dp (s^2/n) m ≤ ∑ m ∈ Finset.range n, dp (s^2/n) m * q^m := by
      apply Finset.sum_le_sum
      intro m hm
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (dp_nonneg _ hx m)
      exact pow_le_pow_of_le_one hq0.le hq1.le (Finset.mem_range.1 hm).le
    have := mul_nonneg (dp_nonneg _ hx n) (pow_nonneg hq0.le n)
    linarith
  have h7 : 1 ≤ Real.exp s * q^n := by
    have h8 : 1 ≤ Real.exp (s/n) * q := by
      have h9 := Real.add_one_le_exp (s/n)
      have h10 : (s/n+1) * q = 1 := by rw [hq]; field_simp; ring
      rw [← h10]
      exact mul_le_mul_of_nonneg_right h9 hq0.le
    have h11 := one_le_pow₀ h8 (n := n)
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn'.ne'] at h11
    exact h11
  have hS : 0 ≤ ∑ m ∈ Finset.range n, dp (s^2/n) m := Finset.sum_nonneg (fun m _ => dp_nonneg _ hx m)
  calc _ ≤ (Real.exp s * q^n) * ∑ m ∈ Finset.range n, dp (s^2/n) m := le_mul_of_one_le_left hS h7
    _ = Real.exp s * (q^n * ∑ m ∈ Finset.range n, dp (s^2/n) m) := by ring
    _ ≤ Real.exp s * Real.exp (Z*s) := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma growth (Z K : ℝ) (hZ0 : 1 ≤ Z) (hZ : ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z)
    (n : ℕ) (hn : 0 < n) (hK : du n ≤ K) (s : ℝ) (hs : 1 ≤ s) :
    n / s^2 * dp (s^2/n) n ≤ Real.exp ((K+Z^2+Z+3)*s) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx : 0 ≤ s^2/n := by positivity
  have hs0 : 0 < s := by linarith
  have h1 := dp_le2 Z hZ0 hZ (s^2/n) hx n hn
  have h2 := sum_dp_bound Z hZ0 hZ n hn s hs0
  have hK0 : 0 ≤ K := (du_nonneg n).trans hK
  have h3 : n / s^2 * dp (s^2/n) n ≤ du n + s^2*Z^2 * ∑ m ∈ Finset.range n, dp (s^2/n) m := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h4 : s^2 ≤ Real.exp (2*s) := by
    have h5 : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    calc s^2 ≤ (Real.exp s)^2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : s^2*Z^2 * ∑ m ∈ Finset.range n, dp (s^2/n) m ≤ Z^2 * Real.exp ((Z+3)*s) := by
    have hS : 0 ≤ ∑ m ∈ Finset.range n, dp (s^2/n) m := Finset.sum_nonneg (fun m _ => dp_nonneg _ hx m)
    calc _ ≤ Real.exp (2*s) * Z^2 * Real.exp ((Z+1)*s) := by
          refine mul_le_mul ?_ h2 hS (by positivity)
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Z^2 * (Real.exp (2*s) * Real.exp ((Z+1)*s)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have h6 : 1 ≤ Real.exp ((Z+3)*s) := Real.one_le_exp (by positivity)
  have h7 : K + Z^2 ≤ Real.exp ((K+Z^2)*s) := by
    have h8 : K+Z^2 ≤ (K+Z^2)*s := le_mul_of_one_le_right (by positivity) hs
    linarith [Real.add_one_le_exp ((K+Z^2)*s)]
  calc _ ≤ K * Real.exp ((Z+3)*s) + Z^2 * Real.exp ((Z+3)*s) := by
        have := le_mul_of_one_le_right hK0 h6
        linarith
    _ = (K+Z^2) * Real.exp ((Z+3)*s) := by ring
    _ ≤ Real.exp ((K+Z^2)*s) * Real.exp ((Z+3)*s) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma dA_succ_le (k n : ℕ) : dA (k+1) n ≤ ∑ m ∈ Finset.range n, du (n-m) * dA k m := by
  rw [dA]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn', Finset.sum_mul]
    apply Finset.sum_le_sum
    intro m _
    rw [mul_assoc, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (du_nonneg _) (dA_nonneg _ _))
    exact_mod_cast Nat.sub_le n m

lemma dA_one (n : ℕ) : dA 1 n = du n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dA, du_zero]
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n-1, by omega⟩
    rw [dA, Finset.sum_range_succ', Finset.sum_eq_zero]
    · have : ((N+1:ℕ):ℝ) ≠ 0 := by positivity
      simp only [dA, Nat.sub_zero, if_true, mul_one, zero_add]
      field_simp
    · intro k _
      simp [dA]

lemma dA_two_le (Z : ℝ) (hZ1 : 1 ≤ Z) (hZ : ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z) (n : ℕ) :
    dA 2 n ≤ Z^2 * n := by
  refine (dA_succ_le 1 n).trans ?_
  simp only [dA_one]
  exact conv_du Z hZ1 hZ n

lemma dA_three_le (Z : ℝ) (hZ1 : 1 ≤ Z) (hZ : ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z) (n : ℕ) :
    dA 3 n ≤ Z^3 * n^2 := by
  refine (dA_succ_le 2 n).trans ?_
  have h1 : ∑ m ∈ Finset.range n, du (n-m) * dA 2 m ≤ ∑ m ∈ Finset.range n, (Z^2 * n) * du (n-m) := by
    apply Finset.sum_le_sum
    intro m hm
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (du_nonneg _)
    refine (dA_two_le Z hZ1 hZ m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast (Finset.mem_range.1 hm).le
  refine h1.trans ?_
  rw [← Finset.mul_sum, range_refl_Ioc du n]
  refine (mul_le_mul_of_nonneg_left (sum_du Z hZ n) (by positivity)).trans (le_of_eq ?_)
  ring

lemma dA_succ_ge (k : ℕ) (g : ℕ → ℝ) (hg : ∀ m, g m ≤ dA k m) (n : ℕ) :
    (∑ m ∈ Finset.range n, ((n:ℝ) - m) * g m) / n ≤ dA (k+1) n := by
  rw [dA]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro m hm
  have hm' := Finset.mem_range.1 hm
  rw [Nat.cast_sub hm'.le]
  have h1 : (0:ℝ) < n - m := by
    have : (m:ℝ) < n := by exact_mod_cast hm'
    linarith
  have h2 := du_ge_one (n-m) (by omega)
  calc ((n:ℝ) - m) * g m ≤ (n-m) * dA k m := mul_le_mul_of_nonneg_left (hg m) h1.le
    _ ≤ ((n-m) * du (n-m)) * dA k m := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h1.le h2) (dA_nonneg _ _)

lemma dA_two_ge (n : ℕ) : ((n:ℝ) - 1)/2 ≤ dA 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := dA_nonneg 2 0
    norm_num; linarith
  · have h := dA_succ_ge 1 (fun m => if m = 0 then 0 else 1) (fun m => by
      rw [dA_one]
      split_ifs with h
      · exact du_nonneg _
      · exact du_ge_one _ (by omega)) n
    refine le_trans (le_of_eq ?_) h
    have h1 : ∀ (y : ℝ) (N : ℕ), ∑ m ∈ Finset.range (N+1), (y - m) * (if m = 0 then (0:ℝ) else 1) = N * y - N*(N+1)/2 := by
      intro y N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; simp; ring
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n-1, by omega⟩
    rw [h1]
    push_cast
    field_simp
    ring

lemma dA_three_ge (n : ℕ) : ((n:ℝ) + 1)*(n-4)/12 ≤ dA 3 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := dA_nonneg 3 0
    norm_num; linarith
  · have h := dA_succ_ge 2 _ dA_two_ge n
    refine le_trans (le_of_eq ?_) h
    have h1 : ∀ (y : ℝ) (N : ℕ), ∑ m ∈ Finset.range N, (y - m) * (((m:ℝ)-1)/2)
        = y * (N*(N-1)/2 - N)/2 - ((N-1)*N*(2*N-1)/6 - N*(N-1)/2)/2 := by
      intro y N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [h1]
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
    ring

lemma dA_four_ge (n : ℕ) (hn : 20 ≤ n) : (n:ℝ)^3/288 ≤ dA 4 n := by
  have h := dA_succ_ge 3 _ dA_three_ge n
  refine le_trans ?_ h
  have h1 : ∀ (y : ℝ) (N : ℕ), ∑ m ∈ Finset.range N, (y - m) * (((m:ℝ)+1)*(m-4)/12)
      = (y * ((N-1)*N*(2*N-1)/6 - 3*(N*(N-1)/2) - 4*N) - (N*(N-1)/2)^2 + 3*((N-1)*N*(2*N-1)/6) + 4*(N*(N-1)/2))/12 := by
    intro y N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h1]
  have hn' : (20:ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by linarith)]
  have h2 : 0 ≤ (n:ℝ) * ((n:ℝ)^3/24 - n^2/2 - 25/12*n - 3/2) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hn'), mul_nonneg (mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hn')) (sub_nonneg.2 hn')]
  nlinarith

lemma poly_core (f : Polynomial ℂ) (h0 : f.coeff 0 ≠ 0) : ∃ (m : ℕ) (v : Fin m → ℂ),
    f = Polynomial.C (f.coeff 0) * ∏ i, (1 + Polynomial.C (v i) * Polynomial.X) ∧
    ∀ i, v i ≠ 0 ∧ f.eval (-(v i)⁻¹) = 0 := by
  have hf : f ≠ 0 := by rintro rfl; simp at h0
  have hs := (IsAlgClosed.splits f).eq_prod_roots
  have hl : ∀ a ∈ f.roots.toList, a ≠ 0 ∧ f.eval a = 0 := by
    intro a ha
    have h1 : f.eval a = 0 := (Polynomial.mem_roots hf).1 (Multiset.mem_toList.1 ha)
    refine ⟨?_, h1⟩
    rintro rfl
    exact h0 (by rw [Polynomial.coeff_zero_eq_eval_zero, h1])
  refine ⟨f.roots.toList.length, fun i => -(f.roots.toList[i])⁻¹, ?_, ?_⟩
  · have h2 : (f.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod = ∏ i : Fin f.roots.toList.length, (Polynomial.X - Polynomial.C (f.roots.toList[i])) := by
      conv_lhs => rw [← Multiset.coe_toList f.roots, Multiset.map_coe, Multiset.prod_coe]
      exact (Fin.prod_univ_fun_getElem f.roots.toList (fun a => Polynomial.X - Polynomial.C a)).symm
    have h3 : ∀ i : Fin f.roots.toList.length, Polynomial.X - Polynomial.C (f.roots.toList[i])
        = Polynomial.C (-(f.roots.toList[i])) * (1 + Polynomial.C (-(f.roots.toList[i])⁻¹) * Polynomial.X) := by
      intro i
      have h := (hl _ (List.getElem_mem i.2)).1
      rw [mul_add, ← mul_assoc, ← Polynomial.C_mul]
      have : -(f.roots.toList[i]) * -(f.roots.toList[i])⁻¹ = 1 := by
        rw [neg_mul_neg]; exact mul_inv_cancel₀ h
      rw [this]
      simp
      ring
    rw [h2, Finset.prod_congr rfl (fun i _ => h3 i), Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← Polynomial.C_mul] at hs
    have h4 := congrArg (fun g => Polynomial.coeff g 0) hs
    simp only [Polynomial.coeff_C_mul] at h4
    rw [Polynomial.coeff_zero_eq_eval_zero (∏ i : Fin _, _), Polynomial.eval_prod] at h4
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, Finset.prod_const_one, mul_one] at h4
    rw [h4]
    exact hs
  · intro i
    have h := hl _ (List.getElem_mem i.2)
    refine ⟨neg_ne_zero.2 (inv_ne_zero h.1), ?_⟩
    simpa using h.2

lemma mahler_core (f : Polynomial ℂ) (c : ℂ) (m : ℕ) (v : Fin m → ℂ)
    (hf : f = Polynomial.C c * ∏ i, (1 + Polynomial.C (v i) * Polynomial.X))
    (r : ℝ) (hr : 0 < r) (hv : ∀ i, v i ≠ 0) (N : ℕ) (hN : ∀ j, N ≤ j → f.coeff j = 0) :
    ‖c‖ * ∏ i, max 1 (r * ‖v i‖) ≤ ∑ j ∈ Finset.range N, ‖f.coeff j‖ * r^j := by
  have h1 : f.comp (Polynomial.C (r:ℂ) * Polynomial.X) = Polynomial.C c * ∏ i, (Polynomial.C (r * v i) * Polynomial.X + Polynomial.C 1) := by
    rw [hf, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp
    ring
  have h2 : ∀ s : Finset (Fin m), (∏ i ∈ s, (Polynomial.C (r * v i) * Polynomial.X + Polynomial.C (1:ℂ))).mahlerMeasure = ∏ i ∈ s, max 1 (r * ‖v i‖) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mahlerMeasure_mul, ih]
      congr 1
      have hne : (r:ℂ) * v a ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (hv a)
      rw [Polynomial.mahlerMeasure_C_mul_X_add_C hne]
      simp [abs_of_pos hr]
      exact max_comm _ _
  have h3 := Polynomial.mahlerMeasure_le_sum_norm_coeff (f.comp (Polynomial.C (r:ℂ) * Polynomial.X))
  rw [h1, Polynomial.mahlerMeasure_mul, h2, Polynomial.mahlerMeasure_const, ← h1] at h3
  refine h3.trans ?_
  rw [Polynomial.sum_def]
  have h4 : ∀ j, ‖(f.comp (Polynomial.C (r:ℂ) * Polynomial.X)).coeff j‖ = ‖f.coeff j‖ * r^j := by
    intro j
    rw [Polynomial.comp_C_mul_X_coeff]
    simp [abs_of_pos hr]
  rw [Finset.sum_congr rfl (fun j _ => h4 j)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    rw [Polynomial.mem_support_iff, Polynomial.comp_C_mul_X_coeff] at hj
    rw [Finset.mem_range]
    by_contra h
    exact hj (by rw [hN j (by omega), zero_mul])
  · intros; positivity

lemma newton_core {m : ℕ} (v : Fin m → ℂ) (s : Finset (Fin m)) :
    (∏ i ∈ s, (1 + Polynomial.C (v i) * Polynomial.X)).coeff 0 = 1 ∧
    (∏ i ∈ s, (1 + Polynomial.C (v i) * Polynomial.X)).coeff 1 = ∑ i ∈ s, v i ∧
    3 * ((∏ i ∈ s, (1 + Polynomial.C (v i) * Polynomial.X)).coeff 1 * (∏ i ∈ s, (1 + Polynomial.C (v i) * Polynomial.X)).coeff 2 - (∏ i ∈ s, (1 + Polynomial.C (v i) * Polynomial.X)).coeff 3) = (∑ i ∈ s, v i)^3 - ∑ i ∈ s, (v i)^3 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    obtain ⟨h0, h1, h3⟩ := ih
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, add_mul, one_mul, mul_assoc,
      Polynomial.coeff_add, Polynomial.coeff_C_mul]
    set F := ∏ i ∈ s, (1 + Polynomial.C (v i) * Polynomial.X)
    have e0 : (Polynomial.X * F).coeff 0 = 0 := by simp
    have e1 : (Polynomial.X * F).coeff 1 = F.coeff 0 := Polynomial.coeff_X_mul F 0
    have e2 : (Polynomial.X * F).coeff 2 = F.coeff 1 := Polynomial.coeff_X_mul F 1
    have e3 : (Polynomial.X * F).coeff 3 = F.coeff 2 := Polynomial.coeff_X_mul F 2
    rw [e0, e1, e2, e3, h0]
    refine ⟨by simp, by rw [h1]; ring, ?_⟩
    rw [← h1] at h3 ⊢
    linear_combination h3

lemma one_le_log4 (y : ℝ) (hy : 4 ≤ y) : 1 ≤ Real.log (max 1 y) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  exact le_trans (by linarith) (le_max_right 1 y)

lemma tail_bound (D : ℝ) (m : ℕ) (v : Fin m → ℂ) (hv : ∀ i, v i ≠ 0)
    (h1 : ∀ k : ℕ, ∑ i, Real.log (max 1 (4^k * ‖v i‖)) ≤ D * 2^k) (k0 : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i => 4^k0 * ‖v i‖ ≤ 1), ‖v i‖ ≤ 8 * D * (1/2)^k0 := by
  have hD : 0 ≤ D := by
    have := h1 0
    have h2 : 0 ≤ ∑ i, Real.log (max 1 (4^0 * ‖v i‖)) :=
      Finset.sum_nonneg (fun i _ => Real.log_nonneg (le_max_left _ _))
    simp only [pow_zero, mul_one] at this h2
    linarith
  have hJ : ∀ i, ∃ J : ℕ, 1 < 4^J * ‖v i‖ := by
    intro i
    have hp : 0 < ‖v i‖ := norm_pos_iff.2 (hv i)
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (1/‖v i‖) (by norm_num : (1:ℝ) < 4)
    exact ⟨J, by rwa [div_lt_iff₀ hp] at hJ⟩
  classical
  let Jf : Fin m → ℕ := fun i => Nat.find (hJ i)
  let J := Finset.univ.sup Jf
  have hpt : ∀ i ∈ Finset.univ.filter (fun i => 4^k0 * ‖v i‖ ≤ 1), ‖v i‖ ≤
      ∑ k ∈ Finset.Ico k0 J, (1/4)^k * Real.log (max 1 (4^(k+2) * ‖v i‖)) := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    have hs : 1 < 4^(Jf i) * ‖v i‖ := Nat.find_spec (hJ i)
    have hlt : k0 < Jf i := by
      by_contra hcon
      have : (4:ℝ)^(Jf i) ≤ 4^k0 := pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_right this (norm_nonneg (v i))
      linarith
    obtain ⟨K, hK⟩ : ∃ K, Jf i = K + 1 := ⟨Jf i - 1, by omega⟩
    have hK1 : 4^K * ‖v i‖ ≤ 1 := by
      have := Nat.find_min (hJ i) (m := K) (by change K < Jf i; omega)
      exact not_lt.1 this
    have hJle : Jf i ≤ J := Finset.le_sup (f := Jf) (Finset.mem_univ i)
    have hmem : K ∈ Finset.Ico k0 J := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => (1/4:ℝ)^k * Real.log (max 1 (4^(k+2) * ‖v i‖)))
      (fun k _ => mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))) hmem)
    have h3 : 1 ≤ Real.log (max 1 (4^(K+2) * ‖v i‖)) := by
      apply one_le_log4
      rw [hK] at hs
      rw [show (4:ℝ)^(K+2) * ‖v i‖ = 4 * (4^(K+1) * ‖v i‖) by ring]
      linarith
    have h4 : ‖v i‖ ≤ (1/4:ℝ)^K := by
      rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
      linarith
    exact h4.trans (le_mul_of_one_le_right (by positivity) h3)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have h5 : ∀ k ∈ Finset.Ico k0 J, ∑ i ∈ Finset.univ.filter (fun i => 4^k0 * ‖v i‖ ≤ 1),
      (1/4)^k * Real.log (max 1 (4^(k+2) * ‖v i‖)) ≤ 4 * D * (1/2)^k := by
    intro k _
    rw [← Finset.mul_sum]
    have h6 : ∑ i ∈ Finset.univ.filter (fun i => 4^k0 * ‖v i‖ ≤ 1), Real.log (max 1 (4^(k+2) * ‖v i‖)) ≤ D * 2^(k+2) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) (h1 (k+2))
      intros; exact Real.log_nonneg (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
    rw [show (1/4:ℝ) = 1/2 * (1/2) by norm_num, mul_pow, pow_add]
    have : (1/2:ℝ)^k * 2^k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (4 * D * (1/2)^k) * this
  refine (Finset.sum_le_sum h5).trans ?_
  rw [← Finset.mul_sum]
  have h7 := geom_sum_Ico_le_of_lt_one (x := (1/2:ℝ)) (m := k0) (n := J) (by norm_num) (by norm_num)
  have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 4 * D)
  refine h8.trans (le_of_eq ?_)
  norm_num
  ring

lemma core (D C1 g : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C1) (hg : 0 < g) : ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
    ∀ (m : ℕ) (v : Fin m → ℂ), (∀ i, v i ≠ 0) →
      (∀ k : ℕ, ∑ i, Real.log (max 1 (4^k * ‖v i‖)) ≤ D * 2^k) →
      0 ≤ ∑ i, (v i).re → ∑ i, (v i).re ≤ C1 →
      g ≤ ∑ i, ((v i)^3).re - (∑ i, (v i).re)^3 →
      ∃ i, ‖-(v i)⁻¹‖ ≤ B ∧ δ ≤ (-(v i)⁻¹).re := by
  set V := Real.exp D with hV
  have hV0 : 0 < V := Real.exp_pos _
  set W := 3*C1^2+3*C1+1+3*V^2 with hW
  have hW0 : 0 < W := by positivity
  set ε := min 1 (g/(2*W)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(16*(D+1)) by positivity) (show (1/2:ℝ) < 1 by norm_num)
  set δ := ε / (2*(V^2*(D*2^(k0+1))+1)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨4^k0, δ, by positivity, hδ0, ?_⟩
  intro m v hv h1 hp0 hp1 hgap
  by_contra hcon
  push Not at hcon
  have hVb : ∀ i, ‖v i‖ ≤ V := by
    intro i
    have h2 := h1 0
    simp only [pow_zero, one_mul, mul_one] at h2
    have h3 := Finset.single_le_sum (f := fun i => Real.log (max 1 ‖v i‖))
      (fun i _ => Real.log_nonneg (le_max_left _ _)) (Finset.mem_univ i)
    have h4 : Real.log (max 1 ‖v i‖) ≤ D := h3.trans h2
    rw [Real.log_le_iff_le_exp (by positivity)] at h4
    exact (le_max_right _ _).trans h4
  have hcnt : ∑ i ∈ Finset.univ.filter (fun i => ¬ 4^k0 * ‖v i‖ ≤ 1), (1:ℝ) ≤ D * 2^(k0+1) := by
    refine le_trans ?_ (h1 (k0+1))
    refine le_trans (Finset.sum_le_sum (g := fun i => Real.log (max 1 (4^(k0+1) * ‖v i‖))) ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
    · intro i hi
      have hi' := (Finset.mem_filter.1 hi).2
      apply one_le_log4
      rw [show (4:ℝ)^(k0+1) * ‖v i‖ = 4 * (4^k0 * ‖v i‖) by ring]
      linarith
    · intros; exact Real.log_nonneg (le_max_left _ _)
  have htail := tail_bound D m v hv h1 k0
  let μ : Fin m → ℝ := fun i => max (-(v i).re) 0
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => le_max_right _ _
  have hsmall : ∀ i, μ i ≤ ‖v i‖ := fun i =>
    max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  have hbig : ∀ i, ¬ 4^k0 * ‖v i‖ ≤ 1 → μ i ≤ δ * V^2 * 1 := by
    intro i hi
    have hp : 0 < ‖v i‖ := norm_pos_iff.2 (hv i)
    have h2 := hcon i (by
      rw [norm_neg, norm_inv, inv_eq_one_div, div_le_iff₀ hp]; linarith)
    rw [Complex.neg_re, Complex.inv_re, Complex.normSq_eq_norm_sq, ← neg_div, div_lt_iff₀ (by positivity)] at h2
    have h3 : ‖v i‖^2 ≤ V^2 := by
      have := hVb i
      gcongr
    have h4 := mul_le_mul_of_nonneg_left h3 hδ0.le
    refine max_le (by linarith) (by positivity)
  set S := ∑ i, μ i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => hμ0 i)
  have hSε : S ≤ ε := by
    rw [hS, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 4^k0 * ‖v i‖ ≤ 1)]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => 4^k0 * ‖v i‖ ≤ 1), μ i ≤ 8 * D * (1/2)^k0 :=
      (Finset.sum_le_sum (fun i _ => hsmall i)).trans htail
    have h3 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 4^k0 * ‖v i‖ ≤ 1), μ i ≤ δ * V^2 * (D * 2^(k0+1)) := by
      refine (Finset.sum_le_sum (fun i hi => hbig i (Finset.mem_filter.1 hi).2)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hcnt (by positivity)
    have h4 : 8 * D * (1/2)^k0 ≤ ε/2 := by
      rw [lt_div_iff₀ (by positivity)] at hk0
      have : 0 < (1/2:ℝ)^k0 := by positivity
      nlinarith
    have h5 : δ * V^2 * (D * 2^(k0+1)) ≤ ε/2 := by
      rw [hδ, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hcube : ∀ i, ((v i)^3).re ≤ ((v i).re + μ i)^3 + 3 * V^2 * μ i := by
    intro i
    have e : ((v i)^3).re = (v i).re^3 - 3 * (v i).re * (v i).im^2 := by
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
    have h2 : (v i).im^2 ≤ V^2 := by
      have h3 := (Complex.abs_im_le_norm (v i)).trans (hVb i)
      rw [← sq_abs]; gcongr
    rw [e]
    rcases le_total 0 (v i).re with h | h
    · have : μ i = 0 := max_eq_right (by linarith)
      rw [this]
      have := mul_nonneg h (sq_nonneg (v i).im)
      nlinarith
    · have : μ i = -(v i).re := max_eq_left (by linarith)
      rw [this]
      have h4 := mul_le_mul_of_nonneg_left h2 (neg_nonneg.2 h)
      have h5 : (v i).re^3 ≤ 0 := by
        have := mul_nonneg (neg_nonneg.2 h) (sq_nonneg (v i).re)
        nlinarith
      nlinarith
  have hb0 : ∀ i, 0 ≤ (v i).re + μ i := fun i => by
    have := le_max_left (-(v i).re) 0
    change 0 ≤ (v i).re + max (-(v i).re) 0
    linarith
  have hsum : ∑ i, ((v i).re + μ i) = ∑ i, (v i).re + S := Finset.sum_add_distrib
  have hcubes : ∑ i, ((v i).re + μ i)^3 ≤ (∑ i, ((v i).re + μ i))^3 := by
    rw [show (∑ i, ((v i).re + μ i))^3 = (∑ i, ((v i).re + μ i)) * (∑ i, ((v i).re + μ i))^2 by ring, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h2 := Finset.single_le_sum (f := fun i => (v i).re + μ i) (fun i _ => hb0 i) (Finset.mem_univ i)
    rw [show ((v i).re + μ i)^3 = ((v i).re + μ i) * ((v i).re + μ i)^2 by ring]
    apply mul_le_mul_of_nonneg_left _ (hb0 i)
    exact pow_le_pow_left₀ (hb0 i) h2 2
  have h6 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcube i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hS] at h6
  rw [hsum] at hcubes
  set p := ∑ i, (v i).re with hp
  have hS1 : S ≤ 1 := hSε.trans (min_le_left _ _)
  have hSg : S * W ≤ g/2 := by
    have h7 : S ≤ g/(2*W) := hSε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h7
    linarith
  have h8 : g ≤ S * (3*p^2 + 3*p*S + S^2 + 3*V^2) := by nlinarith
  have h9 : 3*p^2 + 3*p*S + S^2 + 3*V^2 ≤ W := by
    rw [hW]
    have a1 : p^2 ≤ C1^2 := pow_le_pow_left₀ hp0 hp1 2
    have a2 : p*S ≤ C1*1 := mul_le_mul hp1 hS1 hS0 hC
    have a3 : S^2 ≤ 1 := pow_le_one₀ hS0 hS1
    linarith
  have h10 := mul_le_mul_of_nonneg_left h9 hS0
  linarith

lemma zero_exists (Z K : ℝ) (hZ1 : 1 ≤ Z) (hZ : ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z)
    (hK0 : 1 ≤ K) : ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ n : ℕ, 20 ≤ n → 288*(Z^5+1) ≤ du n → du n ≤ K →
      ∃ w : ℂ, value w n = 0 ∧ ‖w‖ ≤ B/(n:ℝ) ∧ δ/(n:ℝ) ≤ w.re := by
  obtain ⟨B, δ, hB, hδ, H⟩ := core (K+Z^2+Z+3) (Z^2) (3/K^2) (by positivity) (by positivity) (by positivity)
  refine ⟨B, δ, hB, hδ, ?_⟩
  intro n hn hL hU
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  let c : ℕ → ℝ := fun j => dA (j+1) n / n^j
  have hc : ∀ j, 0 ≤ c j := fun j => div_nonneg (dA_nonneg _ _) (by positivity)
  let f : Polynomial ℂ := ∑ j ∈ Finset.range n, Polynomial.C ((c j : ℝ) : ℂ) * Polynomial.X^j
  have hcoef : ∀ j, f.coeff j = if j < n then ((c j : ℝ) : ℂ) else 0 := by
    intro j
    simp [f, Polynomial.coeff_X_pow]
  have hdA0 : dA 0 n = 0 := by simp [dA, hn0.ne']
  have heval : ∀ z : ℂ, z * f.eval z = n * value (z/n) n := by
    intro z
    rw [value_eq _ n n le_rfl, Finset.sum_range_succ', hdA0]
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.ofReal_zero, zero_mul, add_zero, Finset.mul_sum, c]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rw [div_pow]
    field_simp
    try ring
  have hQ : ∀ r : ℝ, 0 < r → ∑ j ∈ Finset.range n, c j * r^j = n / r * dp (r/n) n := by
    intro r hr
    rw [dp, Finset.sum_range_succ', hdA0]
    simp only [zero_mul, add_zero, Finset.mul_sum, c]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_pow]
    field_simp
    try ring
  have c0 : c 0 = du n := by simp [c, dA_one]
  have hdu1 : 1 ≤ du n := du_ge_one n hn0
  have c1 : c 1 ≤ Z^2 := by
    have := dA_two_le Z hZ1 hZ n
    simp only [c, pow_one]
    rw [div_le_iff₀ hn']; exact this
  have c2 : c 2 ≤ Z^3 := by
    have := dA_three_le Z hZ1 hZ n
    simp only [c]
    rw [div_le_iff₀ (by positivity)]; exact this
  have c3 : 1/288 ≤ c 3 := by
    have := dA_four_ge n hn
    simp only [c]
    rw [le_div_iff₀ (by positivity)]
    calc _ = (n:ℝ)^3/288 := by ring
      _ ≤ _ := this
  have f0 : f.coeff 0 = ((du n : ℝ):ℂ) := by rw [hcoef, if_pos hn0, c0]
  have f0' : f.coeff 0 ≠ 0 := by
    rw [f0]; exact_mod_cast (by linarith : (0:ℝ) < du n).ne'
  obtain ⟨m, v, hfv, hv⟩ := poly_core f f0'
  obtain ⟨n0, n1, n3⟩ := newton_core v Finset.univ
  set F := ∏ i, (1 + Polynomial.C (v i) * Polynomial.X) with hF
  have g1 : ((c 1:ℝ):ℂ) = du n * F.coeff 1 := by
    have := hcoef 1
    rw [if_pos (by omega), hfv, Polynomial.coeff_C_mul, f0] at this
    exact this.symm
  have g2 : ((c 2:ℝ):ℂ) = du n * F.coeff 2 := by
    have := hcoef 2
    rw [if_pos (by omega), hfv, Polynomial.coeff_C_mul, f0] at this
    exact this.symm
  have g3 : ((c 3:ℝ):ℂ) = du n * F.coeff 3 := by
    have := hcoef 3
    rw [if_pos (by omega), hfv, Polynomial.coeff_C_mul, f0] at this
    exact this.symm
  have hd0 : (du n : ℝ) ≠ 0 := by linarith
  have hd0c : ((du n : ℝ):ℂ) ≠ 0 := by exact_mod_cast hd0
  have G1 : F.coeff 1 = ((c 1 / du n : ℝ):ℂ) := by push_cast; rw [g1]; field_simp
  have G2 : F.coeff 2 = ((c 2 / du n : ℝ):ℂ) := by push_cast; rw [g2]; field_simp
  have G3 : F.coeff 3 = ((c 3 / du n : ℝ):ℂ) := by push_cast; rw [g3]; field_simp
  have P1 : ∑ i, (v i).re = c 1 / du n := by
    rw [← Complex.re_sum, ← n1, G1, Complex.ofReal_re]
  have P3 : ∑ i, ((v i)^3).re = (c 1/du n)^3 - 3*(c 1/du n * (c 2/du n) - c 3/du n) := by
    have : ∑ i, (v i)^3 = (((c 1/du n)^3 - 3*(c 1/du n * (c 2/du n) - c 3/du n) : ℝ):ℂ) := by
      rw [← n1, G1, G2, G3] at n3
      push_cast at n3 ⊢
      linear_combination n3
    rw [← Complex.re_sum, this, Complex.ofReal_re]
  obtain ⟨i, hi1, hi2⟩ := H m v (fun i => (hv i).1) (by
      intro k
      have hm := mahler_core f (f.coeff 0) m v hfv (4^k) (by positivity) (fun i => (hv i).1) n
        (fun j hj => by rw [hcoef, if_neg (by omega)])
      have e1 : ∑ j ∈ Finset.range n, ‖f.coeff j‖ * ((4:ℝ)^k)^j = ∑ j ∈ Finset.range n, c j * ((4:ℝ)^k)^j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcoef, if_pos (Finset.mem_range.1 hj), Complex.norm_real, Real.norm_of_nonneg (hc j)]
      rw [e1, hQ _ (by positivity), f0, Complex.norm_real, Real.norm_of_nonneg (du_nonneg n),
        show (4:ℝ)^k = (2^k)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at hm
      have hgr := growth Z K hZ1 hZ n hn0 hU (2^k) (one_le_pow₀ (by norm_num))
      have hprod : 0 < ∏ i, max 1 (((2:ℝ)^k)^2 * ‖v i‖) := Finset.prod_pos (fun i _ => by positivity)
      have h5 : ∏ i, max 1 (((2:ℝ)^k)^2 * ‖v i‖) ≤ Real.exp ((K+Z^2+Z+3)*2^k) :=
        (le_mul_of_one_le_left hprod.le hdu1).trans (hm.trans hgr)
      rw [show (4:ℝ)^k = (2^k)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      rw [← Real.log_prod (fun i _ => by positivity), Real.log_le_iff_le_exp hprod]
      exact h5)
    (by rw [P1]; exact div_nonneg (hc 1) (du_nonneg n))
    (by rw [P1]; exact (div_le_self (hc 1) hdu1).trans c1)
    (by
      rw [P1, P3]
      have h6 : c 1 * c 2 ≤ Z^5 := by
        calc _ ≤ Z^2 * Z^3 := mul_le_mul c1 c2 (hc 2) (by positivity)
          _ = _ := by ring
      have h7 : Z^5+1 ≤ du n * c 3 := by
        have := mul_le_mul hL c3 (by norm_num) (by linarith)
        linarith
      have h8 : (c 1/du n)^3 - 3*(c 1/du n * (c 2/du n) - c 3/du n) - (c 1/du n)^3 = 3*(du n * c 3 - c 1 * c 2)/(du n)^2 := by
        field_simp
        ring
      rw [h8]
      apply div_le_div₀ (by linarith) (by linarith) (by positivity)
      gcongr)
  refine ⟨-(v i)⁻¹/n, ?_, ?_, ?_⟩
  · have := heval (-(v i)⁻¹)
    rw [(hv i).2, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hnc
  · rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hi1 hn'.le
  · rw [Complex.div_natCast_re]
    exact div_le_div_of_nonneg_right hi2 hn'.le

lemma exists_M (L : ℝ) : ∃ M : ℕ, 0 < M ∧ ∀ n, 0 < n → M ∣ n → L ≤ du n := by
  obtain ⟨T, hT⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop L).exists
  refine ⟨T.factorial, Nat.factorial_pos T, ?_⟩
  intro n hn hd
  refine hT.trans ?_
  have h1 : ∑ i ∈ Finset.range T, (1:ℝ)/((i:ℝ)+1) = ∑ d ∈ (Finset.range T).image (fun i : ℕ => i+1), ((d:ℝ))⁻¹ := by
    rw [Finset.sum_image (by intro a _ b _ h; exact Nat.succ_injective h)]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    rw [one_div]
  rw [h1, du]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd'
    have := Finset.mem_range.1 hi
    exact Nat.mem_divisors.2 ⟨(Nat.dvd_factorial (Nat.succ_pos i) (by omega)).trans hd, hn.ne'⟩
  · intros; positivity

lemma density (Z : ℝ) (hZ1 : 1 ≤ Z) (hZ : ∀ s : Finset ℕ, ∑ d ∈ s, ((d:ℝ) * √(d:ℝ))⁻¹ ≤ Z)
    (S : Set ℕ) (M n0 : ℕ) (hM : 0 < M)
    (hS : ∀ n, n0 ≤ n → 0 < n → M ∣ n → du n ≤ 4*M*Z → n ∈ S) : 0 < lowerDensity S := by
  classical
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have key : ∀ N : ℕ, 2*M*(3+n0) ≤ N → 1/(4*(M:ℝ)) ≤ (((Finset.range N).filter (· ∈ S)).card : ℝ)/(N:ℝ) := by
    intro N hN
    have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
    have hN' : (0:ℝ) < N := by exact_mod_cast hNpos
    set T := (Finset.range N).filter (· ∈ S)
    let A := (Finset.Ioc 0 (N-1)).filter (fun n => M ∣ n)
    let Bad := (Finset.Ioc 0 (N-1)).filter (fun n => 4*M*Z < du n)
    have hA : A.card = (N-1)/M := Nat.Ioc_filter_dvd_card_eq_div _ _
    have hsub : A ⊆ (T ∪ Bad) ∪ Finset.range n0 := by
      intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
      have h3 := Finset.mem_Ioc.1 h1
      simp only [Finset.mem_union, Finset.mem_range]
      by_cases h4 : n < n0
      · right; exact h4
      · left
        by_cases h5 : du n ≤ 4*M*Z
        · left
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hS n (by omega) h3.1 h2 h5⟩
        · right
          exact Finset.mem_filter.2 ⟨h1, not_le.1 h5⟩
    have hcard : A.card ≤ T.card + Bad.card + n0 := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_range]
      have := Finset.card_union_le T Bad
      omega
    have hBad : (Bad.card : ℝ) * (4*M*Z) ≤ Z * N := by
      have h1 : (Bad.card : ℝ) * (4*M*Z) ≤ ∑ n ∈ Bad, du n := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ (fun n hn => (Finset.mem_filter.1 hn).2.le)
      have h2 : ∑ n ∈ Bad, du n ≤ ∑ n ∈ Finset.Ioc 0 (N-1), du n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => du_nonneg _)
      have h3 := sum_du Z hZ (N-1)
      have h4 : ((N-1:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ Z)
      linarith
    have hBad' : (Bad.card : ℝ) * (4*M) ≤ N := by
      refine le_of_mul_le_mul_left (?_ : Z * _ ≤ Z * _) (by linarith : 0 < Z)
      linarith
    have hdiv : N ≤ M * A.card + M := by
      rw [hA]
      have := Nat.div_add_mod (N-1) M
      have := Nat.mod_lt (N-1) hM
      omega
    have r1 : (N:ℝ) ≤ M * A.card + M := by exact_mod_cast hdiv
    have r2 : (A.card:ℝ) ≤ T.card + Bad.card + n0 := by exact_mod_cast hcard
    have r3 : 2*(M:ℝ)*(3+n0) ≤ N := by exact_mod_cast hN
    have r4 := mul_le_mul_of_nonneg_left r2 hM'.le
    rw [div_le_div_iff₀ (by positivity) hN']
    nlinarith
  have hpos : 0 < 1/(4*(M:ℝ)) := by positivity
  refine lt_of_lt_of_le hpos ?_
  unfold lowerDensity
  refine Filter.le_liminf_of_le ?_ ?_
  · apply Filter.IsBoundedUnder.isCoboundedUnder_ge
    refine Filter.isBoundedUnder_of ⟨1, fun N => ?_⟩
    apply div_le_one_of_le₀ _ (by positivity)
    have := Finset.card_filter_le (Finset.range N) (· ∈ S)
    rw [Finset.card_range] at this
    exact_mod_cast (by convert this)
  · filter_upwards [Filter.eventually_ge_atTop (2*M*(3+n0))] with N hN
    convert key N hN

end Prove2MeDArcaisDistinctZeros.Proof_positive_density_scale

open Prove2MeDArcaisDistinctZeros.Proof_positive_density_scale

theorem Prove2MeDArcaisDistinctZeros.positive_density_scale :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
      0 < lowerDensity {n : ℕ | 0 < n ∧ ∃ w : ℂ,
        value w n=0 ∧ ‖w‖ ≤ B/(n : ℝ) ∧ δ/(n : ℝ) ≤ w.re} := by
  obtain ⟨Z, hZ1, hZ⟩ := exists_Z
  obtain ⟨M, hM, hML⟩ := exists_M (288*(Z^5+1))
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨B, δ, hB, hδ, H⟩ := zero_exists Z (4*M*Z) hZ1 hZ (by nlinarith)
  refine ⟨B, δ, hB, hδ, density Z hZ1 hZ _ M 20 hM ?_⟩
  intro n hn hn0 hd hK
  exact ⟨hn0, H n hn (hML n hn0 hd) hK⟩
