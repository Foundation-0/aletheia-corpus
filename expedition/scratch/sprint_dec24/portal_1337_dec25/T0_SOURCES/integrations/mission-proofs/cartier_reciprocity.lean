-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeHasseCoefficients.Proof_cartier_reciprocity.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeHasseCoefficients

open scoped Classical
open Filter Topology

open Prove2MeHasseCoefficients

namespace Prove2MeHasseCoefficients.Proof_cartier_reciprocity

open Polynomial in
def HCPal {K : Type*} [Field K] (n : ℕ) (f : K[X]) : Prop :=
  f.natDegree ≤ n ∧ reflect n f = f

open Polynomial in
def HCQ {K : Type*} [Field K] (n : ℕ) (F : K[X][X]) : Prop :=
  ∀ k, (n < k → F.coeff k = 0) ∧ (k ≤ n → HCPal (n - k) (F.coeff k))

open Polynomial in
theorem HCPal_zero {K : Type*} [Field K] (n : ℕ) : HCPal n (0 : K[X]) := by
  refine ⟨by simp, by simp⟩

open Polynomial in
theorem HCPal_add {K : Type*} [Field K] {n : ℕ} {f g : K[X]} (hf : HCPal n f) (hg : HCPal n g) :
    HCPal n (f + g) :=
  ⟨natDegree_add_le_of_degree_le hf.1 hg.1, by rw [reflect_add, hf.2, hg.2]⟩

open Polynomial in
theorem HCPal_mul {K : Type*} [Field K] {n m N : ℕ} {f g : K[X]} (hf : HCPal n f) (hg : HCPal m g)
    (hN : N = n + m) : HCPal N (f * g) := by
  subst hN
  refine ⟨(natDegree_mul_le).trans (Nat.add_le_add hf.1 hg.1), ?_⟩
  rw [reflect_mul _ _ hf.1 hg.1, hf.2, hg.2]

open Polynomial in
theorem HCPal_sum {K : Type*} [Field K] {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → K[X])
    (h : ∀ x ∈ s, HCPal n (f x)) : HCPal n (∑ x ∈ s, f x) :=
  Finset.sum_induction f (HCPal n) (fun _ _ ha hb => HCPal_add ha hb) (HCPal_zero n) h

open Polynomial in
theorem HCPal_C {K : Type*} [Field K] (c : K) : HCPal 0 (C c) := by
  refine ⟨by simp, by simp [reflect_C]⟩

open Polynomial in
theorem HCPal_X {K : Type*} [Field K] : HCPal 2 (X : K[X]) := by
  refine ⟨by simp, ?_⟩
  have := reflect_monomial (R := K) 2 1
  simpa [revAt_le] using this

open Polynomial in
theorem HCPal_X1 {K : Type*} [Field K] : HCPal 1 (X + 1 : K[X]) := by
  refine ⟨?_, ?_⟩
  · exact natDegree_add_le_of_degree_le (by simp) (by simp)
  · rw [reflect_add]
    have h1 := reflect_monomial (R := K) 1 1
    have h2 := reflect_C (R := K) 1 1
    rw [pow_one, revAt_le (le_refl _)] at h1
    rw [map_one, pow_one, one_mul] at h2
    simp only [Nat.sub_self, pow_zero] at h1
    rw [h1, h2]; ring

open Polynomial in
theorem HCQ_mul {K : Type*} [Field K] {n m N : ℕ} {F G : K[X][X]} (hF : HCQ n F) (hG : HCQ m G)
    (hN : N = n + m) : HCQ N (F * G) := by
  subst hN
  intro k
  rw [coeff_mul]
  constructor
  · intro hk
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : n < x.1
    · rw [(hF x.1).1 h1, zero_mul]
    · rw [(hG x.2).1 (by omega), mul_zero]
  · intro hk
    apply HCPal_sum
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : n < x.1
    · rw [(hF x.1).1 h1, zero_mul]; exact HCPal_zero _
    by_cases h2 : m < x.2
    · rw [(hG x.2).1 h2, mul_zero]; exact HCPal_zero _
    exact HCPal_mul ((hF x.1).2 (by omega)) ((hG x.2).2 (by omega)) (by omega)

open Polynomial in
theorem HCQ_one {K : Type*} [Field K] : HCQ 0 (1 : K[X][X]) := by
  intro k
  constructor
  · intro hk
    rw [coeff_one, if_neg (by omega)]
  · intro hk
    have : k = 0 := by omega
    subst this
    rw [coeff_one, if_pos rfl]
    simpa using HCPal_C (1 : K)

open Polynomial in
theorem HCQ_pow {K : Type*} [Field K] {n : ℕ} {F : K[X][X]} (hF : HCQ n F) (m : ℕ) :
    HCQ (m * n) (F ^ m) := by
  induction m with
  | zero => simpa using HCQ_one
  | succ m ih =>
    rw [pow_succ]
    exact HCQ_mul ih hF (by ring)

open Polynomial in
theorem HCQ_add {K : Type*} [Field K] {n : ℕ} {F G : K[X][X]} (hF : HCQ n F) (hG : HCQ n G) :
    HCQ n (F + G) := by
  intro k
  rw [coeff_add]
  constructor
  · intro hk; rw [(hF k).1 hk, (hG k).1 hk, add_zero]
  · intro hk; exact HCPal_add ((hF k).2 hk) ((hG k).2 hk)

open Polynomial in
theorem HCQ_mono {K : Type*} [Field K] {n i : ℕ} {f : K[X]} (hi : i ≤ n) (hf : HCPal (n - i) f) :
    HCQ n (C f * X ^ i) := by
  intro k
  rw [coeff_C_mul_X_pow]
  constructor
  · intro hk; rw [if_neg (by omega)]
  · intro hk
    split_ifs with h
    · subst h; exact hf
    · exact HCPal_zero _

open Polynomial in
theorem HCPal_lin {K : Type*} [Field K] (c : K) : HCPal 1 (C c * (X + 1) : K[X]) :=
  HCPal_mul (HCPal_C c) HCPal_X1 rfl

open Polynomial in
theorem HCPal_one' {K : Type*} [Field K] (n : ℕ) : HCPal (n - n) (1 : K[X]) := by
  simpa using HCPal_C (1 : K)

open Polynomial in
theorem HCQ_quad {K : Type*} [Field K] (a b : K) :
    HCQ 2 ((X + C (C a * X + C b)) * (X + C (C b * X + C a)) : K[X][X]) := by
  have e : ((X + C (C a * X + C b)) * (X + C (C b * X + C a)) : K[X][X]) =
      C 1 * X ^ 2 + C (C (a + b) * (X + 1)) * X ^ 1 +
        C (C (a * b) * ((X + 1) * (X + 1)) + C ((a - b) ^ 2) * X) * X ^ 0 := by
    simp only [map_add, map_mul, map_sub, map_pow, map_one]
    ring
  rw [e]
  refine HCQ_add (HCQ_add (HCQ_mono (by norm_num) (HCPal_one' 2))
    (HCQ_mono (by norm_num) (HCPal_lin _))) (HCQ_mono (by norm_num) ?_)
  exact HCPal_add (HCPal_mul (HCPal_C _) (HCPal_mul HCPal_X1 HCPal_X1 rfl) rfl)
    (HCPal_mul (HCPal_C _) HCPal_X rfl)

open Polynomial in
theorem HCQ_cub {K : Type*} [Field K] (c d e f g : K) :
    HCQ 3 (X ^ 3 + C (C c * (X + 1)) * X ^ 2 + C (C d * (X + 1) ^ 2 + C e * X) * X +
      C (C f * (X + 1) ^ 3 + C g * X * (X + 1)) : K[X][X]) := by
  have eq : (X ^ 3 + C (C c * (X + 1)) * X ^ 2 + C (C d * (X + 1) ^ 2 + C e * X) * X +
      C (C f * (X + 1) ^ 3 + C g * X * (X + 1)) : K[X][X]) =
      C 1 * X ^ 3 + C (C c * (X + 1)) * X ^ 2 +
        C (C d * ((X + 1) * (X + 1)) + C e * X) * X ^ 1 +
        C (C f * ((X + 1) * (X + 1) * (X + 1)) + C g * (X * (X + 1))) * X ^ 0 := by
    simp only [map_add, map_mul, map_sub, map_pow, map_one]
    ring
  rw [eq]
  refine HCQ_add (HCQ_add (HCQ_add (HCQ_mono (by norm_num) (HCPal_one' 3))
    (HCQ_mono (by norm_num) (HCPal_lin _))) (HCQ_mono (by norm_num) ?_))
    (HCQ_mono (by norm_num) ?_)
  · exact HCPal_add (HCPal_mul (HCPal_C _) (HCPal_mul HCPal_X1 HCPal_X1 rfl) rfl)
      (HCPal_mul (HCPal_C _) HCPal_X rfl)
  · exact HCPal_add
      (HCPal_mul (HCPal_C _) (HCPal_mul (HCPal_mul HCPal_X1 HCPal_X1 rfl) HCPal_X1 rfl) rfl)
      (HCPal_mul (HCPal_C _) (HCPal_mul HCPal_X HCPal_X1 rfl) rfl)

open Polynomial in
theorem HCQ_family {K : Type*} [Field K] (u : K) : HCQ 5 (family u) := by
  unfold family
  exact HCQ_mul (HCQ_quad _ _) (HCQ_cub _ _ _ _ _) rfl

open Polynomial in
theorem HC_final {K : Type*} [Field K] {d k : ℕ} {c : K[X]} (hc : HCPal (d - k) c) (hk : k ≤ d) :
    (∀ j : ℕ, d < j+k → c.coeff j = 0) ∧
    ∀ j : ℕ, j+k ≤ d → c.coeff j = c.coeff (d-k-j) := by
  constructor
  · intro j hj
    exact coeff_eq_zero_of_natDegree_lt (by have := hc.1; omega)
  · intro j hj
    conv_lhs => rw [← hc.2]
    rw [coeff_reflect, revAt_le (by omega)]

end Prove2MeHasseCoefficients.Proof_cartier_reciprocity

open Prove2MeHasseCoefficients.Proof_cartier_reciprocity

theorem Prove2MeHasseCoefficients.cartier_reciprocity (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (h17 : p ≠ 17) {K : Type*} [Field K] [CharP K p]
    (u : K) (hu : u^2 = u + 4) (k : ℕ) :
    let d := 5*((p-1)/2)
    let c := (family u ^ ((p-1)/2)).coeff k
    (∀ j : ℕ, d < j+k → c.coeff j = 0) ∧
    ∀ j : ℕ, j+k ≤ d → c.coeff j = c.coeff (d-k-j) := by
  intro d c
  have hQ := HCQ_pow (HCQ_family u) ((p-1)/2)
  have hd : (p-1)/2 * 5 = d := by simp only [d]; ring
  rw [hd] at hQ
  by_cases hk : k ≤ d
  · exact HC_final ((hQ k).2 hk) hk
  · have hc : c = 0 := (hQ k).1 (by omega)
    rw [hc]
    constructor
    · intro j _; simp
    · intro j hj; omega
